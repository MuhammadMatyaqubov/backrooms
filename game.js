/**
 * BACKROOMS Level 0 — Full rewrite
 * - Venom/symbiote creature (black liquid, tendrils)
 * - 1st screamer → creature respawns far, 2nd → kills
 * - 8 rectangular holes exit room (jump to escape)
 * - Jump mechanic (space)
 * - 3D bedroom intro + 3D morning wake-up with person model
 * - Enhanced graphics
 * file:// safe
 */
(function () {
  "use strict";
  if (typeof THREE === "undefined") { alert("three.min.js yuklanmadi."); return; }

  // ─── PointerLockControls ────────────────────────────────
  function PointerLockControls(camera, domElement) {
    var scope = this;
    this.domElement = domElement || document.body;
    this.isLocked = false;
    var pitchObject = new THREE.Object3D();
    pitchObject.add(camera);
    var yawObject = new THREE.Object3D();
    yawObject.position.y = PLAYER_H;
    yawObject.add(pitchObject);
    var PI_2 = Math.PI / 2;
    var lockEvent = { type: "lock" };
    var unlockEvent = { type: "unlock" };
    function onMouseMove(e) {
      if (!scope.isLocked) return;
      yawObject.rotation.y -= (e.movementX || 0) * 0.002;
      pitchObject.rotation.x -= (e.movementY || 0) * 0.002;
      pitchObject.rotation.x = Math.max(-PI_2, Math.min(PI_2, pitchObject.rotation.x));
    }
    function onPLChange() {
      if (document.pointerLockElement === scope.domElement) {
        scope.dispatchEvent(lockEvent); scope.isLocked = true;
      } else {
        scope.dispatchEvent(unlockEvent); scope.isLocked = false;
      }
    }
    this.connect = function () {
      document.addEventListener("mousemove", onMouseMove, false);
      document.addEventListener("pointerlockchange", onPLChange, false);
    };
    this.getObject = function () { return yawObject; };
    this.lock = function () { this.domElement.requestPointerLock(); };
    this.unlock = function () { document.exitPointerLock(); };
    this.connect();
  }
  PointerLockControls.prototype = Object.create(THREE.EventDispatcher.prototype);
  PointerLockControls.prototype.constructor = PointerLockControls;

  // ─── Config ─────────────────────────────────────────────
  var CELL = 6, WALL_H = 3.2, MAZE_W = 21, MAZE_H = 21, PLAYER_H = 1.65;
  var WALK_SPEED = 4.2, RUN_SPEED = 7.5, ENTITY_SPEED = 3.5, ENTITY_CHASE = 5.5;
  var MAX_LIGHTS = 6, LIGHT_RANGE = CELL * 3.4, RENDER_DIST = 60;
  var GRAVITY = 22, JUMP_VEL = 8.5;
  var isMobile = /Android|webOS|iPhone|iPad|iPod|BlackBerry|IEMobile|Opera Mini/i.test(navigator.userAgent) || (navigator.maxTouchPoints > 0 && window.innerWidth < 768);

  // ─── DOM ────────────────────────────────────────────────
  var blocker = document.getElementById("blocker");
  var startBtn = document.getElementById("startBtn");
  var hud = document.getElementById("hud");
  var staminaFill = document.getElementById("stamina-fill");
  var sanityFill = document.getElementById("sanity-fill");
  var messageEl = document.getElementById("message");
  var proximityEl = document.getElementById("proximity");
  var staticEl = document.getElementById("static");
  var deathScreen = document.getElementById("death-screen");
  var winScreen = document.getElementById("win-screen");
  var restartBtn = document.getElementById("restartBtn");
  var winRestartBtn = document.getElementById("winRestartBtn");
  var screamerEl = document.getElementById("screamer");
  var screamerCanvas = document.getElementById("screamer-canvas");
  var introScreen = document.getElementById("intro-screen");
  var introCanvas = document.getElementById("intro-canvas");
  var introOverlay = document.getElementById("intro-overlay");
  var introText = document.getElementById("intro-text");
  var morningCanvas = document.getElementById("morning-canvas");

  // ─── State ──────────────────────────────────────────────
  var scene, camera, renderer, controls;
  var maze = [], openList = [], fixturePositions = [], dynamicLights = [];
  var levelRoot = null;
  var exitHoles = [], holeLights = [];
  var entity = null, entityTarget = new THREE.Vector3();
  var entityState = "wander", entityTimer = 0, lastKnown = new THREE.Vector3();
  var stamina = 100, sanity = 100, alive = true, won = false;
  var clock = new THREE.Clock();
  var move = { f: false, b: false, l: false, r: false, run: false };
  var footTimer = 0, msgTimer = 0;
  var audioCtx = null, humGain = null, buzzGain = null;
  var started = false, tmpV = new THREE.Vector3();
  var lightAssignTimer = 0, sharedTex = null, sharedMats = null;
  var dummy = new THREE.Object3D();
  var heartbeatTimer = 0, screamerActive = false;
  var entityDrips = [];
  var encounterCount = 0, respawnTimer = 0, respawnPending = false;
  var jumpVel = 0, onGround = true;
  var menuScene, menuCamera, menuRenderer, menuCreature, menuClock;
  var introActive = false, introTimer = 0;
  var morningActive = false, morningTimer = 0;
  var introUnlockHandler = null;
  var introRenderer3D = null, introScene3D = null, introCamera3D = null;
  var introFigureParts = null, introAnimId = 0;
  var morningRenderer3D = null, morningScene3D = null, morningCamera3D = null;
  var paused = false;
  var touchMoveId = -1, touchLookId = -1;
  var touchMoveStart = { x: 0, y: 0 }, touchMoveCur = { x: 0, y: 0 };
  var touchLookLast = { x: 0, y: 0 };
  var _yawObj = null, _pitchObj = null;
  var JOYSTICK_DEAD = 0.15;

  // ─── Maze ───────────────────────────────────────────────
  function generateMaze(w, h) {
    var grid = [], y, x, i;
    for (y = 0; y < h; y++) { grid[y] = []; for (x = 0; x < w; x++) grid[y][x] = 1; }
    var dirs = [[0,-2],[0,2],[-2,0],[2,0]];
    function shuffle(a) {
      for (var i = a.length - 1; i > 0; i--) { var j = (Math.random()*(i+1))|0; var t=a[i]; a[i]=a[j]; a[j]=t; } return a;
    }
    function carve(cx,cy) {
      grid[cy][cx]=0; var order=shuffle(dirs.slice());
      for(var k=0;k<order.length;k++){var dx=order[k][0],dy=order[k][1],nx=cx+dx,ny=cy+dy;
        if(nx>0&&ny>0&&nx<w-1&&ny<h-1&&grid[ny][nx]===1){grid[cy+dy/2][cx+dx/2]=0;carve(nx,ny);}}
    }
    carve(1,1);
    for(i=0;i<Math.floor(w*h*0.08);i++){x=1+((Math.random()*(w-2))|0);y=1+((Math.random()*(h-2))|0);
      if(grid[y][x]===1){var o=0;if(grid[y-1][x]===0)o++;if(grid[y+1][x]===0)o++;if(grid[y][x-1]===0)o++;if(grid[y][x+1]===0)o++;if(o>=2)grid[y][x]=0;}}
    for(i=0;i<12;i++){x=2+((Math.random()*(w-4))|0);y=2+((Math.random()*(h-4))|0);
      for(var dy=0;dy<2;dy++)for(var dx=0;dx<2;dx++)if(x+dx<w-1&&y+dy<h-1)grid[y+dy][x+dx]=0;}
    return grid;
  }
  function worldToCell(wx,wz){return{cx:Math.floor(wx/CELL+MAZE_W/2),cz:Math.floor(wz/CELL+MAZE_H/2)};}
  function cellToWorld(cx,cz){return{x:(cx-MAZE_W/2+0.5)*CELL,z:(cz-MAZE_H/2+0.5)*CELL};}
  function isWall(wx,wz){if(isNaN(wx)||isNaN(wz))return true;var c=worldToCell(wx,wz);if(c.cx<0||c.cz<0||c.cx>=MAZE_W||c.cz>=MAZE_H)return true;return maze[c.cz][c.cx]===1;}

  // ─── Textures ───────────────────────────────────────────
  function getTextures() {
    if (sharedTex) return sharedTex;
    var SIZE = 256;
    function tex(draw, rx, ry) {
      var c = document.createElement("canvas"); c.width = SIZE; c.height = SIZE;
      var ctx = c.getContext("2d"); draw(ctx, SIZE);
      var t = new THREE.CanvasTexture(c); t.wrapS = t.wrapT = THREE.RepeatWrapping;
      t.repeat.set(rx, ry); t.generateMipmaps = true;
      t.minFilter = THREE.LinearMipmapLinearFilter; t.magFilter = THREE.LinearFilter;
      t.anisotropy = 4; if (t.encoding !== undefined) t.encoding = THREE.sRGBEncoding;
      t.needsUpdate = true; return t;
    }
    sharedTex = {
      wall: tex(function(ctx,S){
        var base=ctx.createLinearGradient(0,0,0,S);base.addColorStop(0,"#d4c25a");base.addColorStop(0.7,"#c8b44a");base.addColorStop(1,"#a89238");
        ctx.fillStyle=base;ctx.fillRect(0,0,S,S);var colW=S/4;
        for(var col=0;col<4;col++){var x0=col*colW;ctx.strokeStyle="rgba(120,100,30,0.25)";ctx.lineWidth=2;ctx.beginPath();ctx.moveTo(x0+0.5,0);ctx.lineTo(x0+0.5,S);ctx.stroke();
          for(var row=0;row<6;row++){var cy=20+row*42,cx=x0+colW*0.5;ctx.strokeStyle="rgba(140,115,35,0.35)";ctx.lineWidth=1.5;ctx.beginPath();ctx.moveTo(cx,cy-10);ctx.lineTo(cx+10,cy);ctx.lineTo(cx,cy+10);ctx.lineTo(cx-10,cy);ctx.closePath();ctx.stroke();}}
        for(var i=0;i<6000;i++){var n=Math.random();ctx.fillStyle="rgba("+(180+n*40)+","+(160+n*30)+","+(60+n*20)+","+(0.03+n*0.06)+")";ctx.fillRect(Math.random()*S,Math.random()*S,1+Math.random()*2,1+Math.random()*2);}
        for(i=0;i<10;i++){var gx=Math.random()*S,gy=S*0.4+Math.random()*S*0.6,gr=25+Math.random()*50;var g=ctx.createRadialGradient(gx,gy,0,gx,gy,gr);g.addColorStop(0,"rgba(90,75,25,0.35)");g.addColorStop(0.5,"rgba(70,60,20,0.15)");g.addColorStop(1,"rgba(70,60,20,0)");ctx.fillStyle=g;ctx.fillRect(0,0,S,S);}
        var dirt=ctx.createLinearGradient(0,S*0.75,0,S);dirt.addColorStop(0,"rgba(60,50,20,0)");dirt.addColorStop(1,"rgba(50,40,15,0.4)");ctx.fillStyle=dirt;ctx.fillRect(0,0,S,S);
        ctx.fillStyle="rgba(90,75,30,0.55)";ctx.fillRect(0,S-14,S,14);ctx.fillStyle="rgba(40,35,15,0.35)";ctx.fillRect(0,S-16,S,3);
      },1,1),
      floor: tex(function(ctx,S){
        ctx.fillStyle="#7a6a38";ctx.fillRect(0,0,S,S);
        for(var i=0;i<12000;i++){var r=90+Math.random()*50,g=80+Math.random()*40,b=35+Math.random()*25;ctx.fillStyle="rgba("+r+","+g+","+b+","+(0.08+Math.random()*0.15)+")";ctx.fillRect(Math.random()*S,Math.random()*S,1+Math.random()*2,1+Math.random()*2);}
        for(i=0;i<8;i++){var gx=Math.random()*S,gy=Math.random()*S,gr=20+Math.random()*45;var grad=ctx.createRadialGradient(gx,gy,0,gx,gy,gr);grad.addColorStop(0,"rgba(40,38,18,0.55)");grad.addColorStop(0.4,"rgba(55,50,22,0.3)");grad.addColorStop(1,"rgba(50,45,20,0)");ctx.fillStyle=grad;ctx.fillRect(0,0,S,S);}
      },1,1),
      ceil: tex(function(ctx,S){
        ctx.fillStyle="#e8e0c8";ctx.fillRect(0,0,S,S);
        ctx.strokeStyle="rgba(130,120,95,0.55)";ctx.lineWidth=4;
        ctx.strokeRect(2,2,S/2-4,S/2-4);ctx.strokeRect(S/2+2,2,S/2-4,S/2-4);ctx.strokeRect(2,S/2+2,S/2-4,S/2-4);ctx.strokeRect(S/2+2,S/2+2,S/2-4,S/2-4);
        for(var i=0;i<6;i++){var gx=Math.random()*S,gy=Math.random()*S;var g=ctx.createRadialGradient(gx,gy,0,gx,gy,15+Math.random()*25);g.addColorStop(0,"rgba(140,125,80,0.4)");g.addColorStop(1,"rgba(140,125,80,0)");ctx.fillStyle=g;ctx.fillRect(0,0,S,S);}
      },1,1),
      skin: tex(function(ctx,S){
        ctx.fillStyle="#1a1210";ctx.fillRect(0,0,S,S);
        for(var i=0;i<1500;i++){var v=18+Math.random()*30;ctx.fillStyle="rgba("+(v+20)+","+v+","+(v-5)+",0.35)";ctx.fillRect(Math.random()*S,Math.random()*S,2+Math.random()*3,2);}
      },2,2),
    };
    return sharedTex;
  }

  function getMats() {
    if (sharedMats) return sharedMats;
    var t = getTextures();
    sharedMats = {
      wall: new THREE.MeshPhongMaterial({ map: t.wall, color: 0xffffff, shininess: 12, specular: 0x333022 }),
      floor: new THREE.MeshPhongMaterial({ map: t.floor, color: 0xffffff, shininess: 8, specular: 0x222218 }),
      ceil: new THREE.MeshPhongMaterial({ map: t.ceil, color: 0xffffff, shininess: 25, specular: 0x444438 }),
      fixture: new THREE.MeshBasicMaterial({ color: 0xfff8e8 }),
      holeFrame: new THREE.MeshPhongMaterial({ color: 0x222218, shininess: 5 }),
      holeGlow: new THREE.MeshBasicMaterial({ color: 0x10ff30, transparent: true, opacity: 0.35 }),
    };
    return sharedMats;
  }

  function fixInstanceBounds(mesh) {
    mesh.frustumCulled = false;
    var ext = Math.max(MAZE_W, MAZE_H) * CELL;
    mesh.geometry.boundingSphere = new THREE.Sphere(new THREE.Vector3(0, WALL_H / 2, 0), ext);
    if (mesh.geometry.computeBoundingBox) mesh.geometry.boundingBox = new THREE.Box3(new THREE.Vector3(-ext,-1,-ext), new THREE.Vector3(ext,WALL_H+1,ext));
  }
  function setInst(mesh,i,x,y,z,sx,sy,sz){dummy.position.set(x,y,z);dummy.scale.set(sx||1,sy||1,sz||1);dummy.rotation.set(0,0,0);dummy.updateMatrix();mesh.setMatrixAt(i,dummy.matrix);}
  function setInstRX(mesh,i,x,y,z,rx){dummy.position.set(x,y,z);dummy.scale.set(1,1,1);dummy.rotation.set(rx,0,0);dummy.updateMatrix();mesh.setMatrixAt(i,dummy.matrix);}

  // ─── Level ──────────────────────────────────────────────
  function buildLevel() {
    maze = generateMaze(MAZE_W, MAZE_H);
    openList = []; fixturePositions = []; exitHoles = []; holeLights = [];
    if (levelRoot) { scene.remove(levelRoot); levelRoot.traverse(function(o){if(o.geometry)o.geometry.dispose();}); }
    levelRoot = new THREE.Group(); scene.add(levelRoot);
    var mats = getMats();
    var walls = [], floors = [];

    // find farthest open cell for exit room center
    var farList = [];
    for (var cz=0;cz<MAZE_H;cz++)for(var cx=0;cx<MAZE_W;cx++){if(maze[cz][cx]===0){var d=Math.abs(cx-1)+Math.abs(cz-1);if(d>8)farList.push({x:cx,z:cz,d:d});}}
    farList.sort(function(a,b){return b.d-a.d;});
    var exitCx = farList.length ? farList[0].x : MAZE_W-3;
    var exitCz = farList.length ? farList[0].z : MAZE_H-3;
    // carve 3x3 room for exit holes
    for(var dy=-1;dy<=1;dy++)for(var dx=-1;dx<=1;dx++){var nx=exitCx+dx,nz=exitCz+dy;if(nx>0&&nx<MAZE_W-1&&nz>0&&nz<MAZE_H-1)maze[nz][nx]=0;}

    for (cz=0;cz<MAZE_H;cz++)for(var cx2=0;cx2<MAZE_W;cx2++){
      var pos=cellToWorld(cx2,cz);
      if(maze[cz][cx2]===1){walls.push(pos);}else{floors.push(pos);openList.push({x:cx2,z:cz,wx:pos.x,wz:pos.z});if((cx2+cz)%2===0)fixturePositions.push({x:pos.x,z:pos.z});}
    }

    var wallGeo=new THREE.BoxBufferGeometry(CELL,WALL_H,CELL);
    var wallMesh=new THREE.InstancedMesh(wallGeo,mats.wall,walls.length);
    for(var i=0;i<walls.length;i++)setInst(wallMesh,i,walls[i].x,WALL_H/2,walls[i].z);
    wallMesh.instanceMatrix.needsUpdate=true;fixInstanceBounds(wallMesh);levelRoot.add(wallMesh);

    var planeGeo=new THREE.PlaneBufferGeometry(CELL,CELL);
    var floorMesh=new THREE.InstancedMesh(planeGeo,mats.floor,floors.length);
    var ceilMesh=new THREE.InstancedMesh(planeGeo.clone?planeGeo.clone():planeGeo,mats.ceil,floors.length);
    for(i=0;i<floors.length;i++){setInstRX(floorMesh,i,floors[i].x,0.01,floors[i].z,-Math.PI/2);setInstRX(ceilMesh,i,floors[i].x,WALL_H-0.01,floors[i].z,Math.PI/2);}
    floorMesh.instanceMatrix.needsUpdate=true;ceilMesh.instanceMatrix.needsUpdate=true;
    fixInstanceBounds(floorMesh);fixInstanceBounds(ceilMesh);levelRoot.add(floorMesh);levelRoot.add(ceilMesh);

    var fixGeo=new THREE.BoxBufferGeometry(1.4,0.08,0.5);
    var fixMesh=new THREE.InstancedMesh(fixGeo,mats.fixture,Math.max(fixturePositions.length,1));
    for(i=0;i<fixturePositions.length;i++)setInst(fixMesh,i,fixturePositions[i].x,WALL_H-0.05,fixturePositions[i].z);
    fixMesh.instanceMatrix.needsUpdate=true;fixMesh.count=fixturePositions.length;fixInstanceBounds(fixMesh);levelRoot.add(fixMesh);

    // ─── 8 exit holes room ────────────────────────────────
    var rc = cellToWorld(exitCx, exitCz);
    var holeOff = [[-1,-1],[0,-1],[1,-1],[-1,0],[1,0],[-1,1],[0,1],[1,1]];
    for(i=0;i<holeOff.length;i++){
      var hx=rc.x+holeOff[i][0]*CELL*0.9, hz=rc.z+holeOff[i][1]*CELL*0.9;
      exitHoles.push({x:hx,z:hz});
      // hole floor (dark pit)
      var pit=new THREE.Mesh(new THREE.PlaneBufferGeometry(CELL*0.65,CELL*0.65),new THREE.MeshBasicMaterial({color:0x020802}));
      pit.rotation.x=-Math.PI/2;pit.position.set(hx,0.005,hz);levelRoot.add(pit);
      // green glow ring
      var ring=new THREE.Mesh(new THREE.PlaneBufferGeometry(CELL*0.72,CELL*0.72),mats.holeGlow);
      ring.rotation.x=-Math.PI/2;ring.position.set(hx,0.01,hz);levelRoot.add(ring);
      // frame edges
      var fw=CELL*0.7,fd=0.08;
      var ef=new THREE.Mesh(new THREE.BoxBufferGeometry(fw,fd,fd),mats.holeFrame);ef.position.set(hx,fd/2,hz-CELL*0.33);levelRoot.add(ef);
      var eb=new THREE.Mesh(new THREE.BoxBufferGeometry(fw,fd,fd),mats.holeFrame);eb.position.set(hx,fd/2,hz+CELL*0.33);levelRoot.add(eb);
      var el=new THREE.Mesh(new THREE.BoxBufferGeometry(fd,fd,fw),mats.holeFrame);el.position.set(hx-CELL*0.33,fd/2,hz);levelRoot.add(el);
      var er=new THREE.Mesh(new THREE.BoxBufferGeometry(fd,fd,fw),mats.holeFrame);er.position.set(hx+CELL*0.33,fd/2,hz);levelRoot.add(er);
      // green point light per hole
      var hl=new THREE.PointLight(0x20ff40,0.35,6,2);hl.position.set(hx,-0.3,hz);levelRoot.add(hl);
      holeLights.push(hl);
    }
    // room ambient green glow
    var rg=new THREE.PointLight(0x18cc30,0.6,14,1.5);rg.position.set(rc.x,2.8,rc.z);levelRoot.add(rg);

    // ─── Entity spawn far from exit ───────────────────────
    var far2=[];
    for(i=0;i<openList.length;i++){var c=openList[i];if(Math.abs(c.wx-rc.x)+Math.abs(c.wz-rc.z)>18)far2.push(c);}
    var ec=far2.length?far2[(Math.random()*far2.length)|0]:openList[(Math.random()*openList.length)|0];
    createEntity(ec.wx,ec.wz);
  }

  // ─── Venom / Symbiote Creature Model ────────────────────
  function buildCreatureModel(isMenu) {
    var g = new THREE.Group();
    // materials — glossy black symbiote
    var bodyMat = new THREE.MeshPhongMaterial({
      color: isMenu ? 0x444040 : 0x0c0c0c,
      emissive: isMenu ? 0x1a1818 : 0x060606,
      emissiveIntensity: isMenu ? 0.5 : 0.25,
      shininess: isMenu ? 90 : 130,
      specular: isMenu ? 0x999999 : 0x666666,
      transparent: true,
      opacity: isMenu ? 0.95 : 0.88,
    });
    var headMat = new THREE.MeshPhongMaterial({
      color: isMenu ? 0x3a3838 : 0x0a0a0a,
      emissive: isMenu ? 0x151212 : 0x040404,
      emissiveIntensity: isMenu ? 0.4 : 0.2,
      shininess: isMenu ? 100 : 140,
      specular: isMenu ? 0xaaaaaa : 0x777777,
    });
    var tendrilMat = new THREE.MeshPhongMaterial({
      color: isMenu ? 0x333030 : 0x080808,
      emissive: isMenu ? 0x121010 : 0x030303,
      shininess: 120,
      specular: 0x555555,
      transparent: true,
      opacity: isMenu ? 0.8 : 0.7,
    });
    var eyeW = new THREE.MeshBasicMaterial({ color: 0xffffff });
    var pupilM = new THREE.MeshBasicMaterial({ color: 0x050505 });

    // ── Head (elongated alien skull) ──
    var head = new THREE.Mesh(new THREE.SphereBufferGeometry(0.2,12,10), headMat);
    head.scale.set(0.85,1.2,1.1); head.position.set(0,2.6,0.04); g.add(head);

    // Jaw
    var jaw = new THREE.Mesh(new THREE.BoxBufferGeometry(0.3,0.1,0.24), headMat);
    jaw.position.set(0,2.32,0.1); jaw.rotation.x=0.3; g.add(jaw);

    // Mouth cavity
    var mouth = new THREE.Mesh(new THREE.BoxBufferGeometry(0.22,0.06,0.12), new THREE.MeshBasicMaterial({color:0x030101}));
    mouth.position.set(0,2.36,0.2); g.add(mouth);

    // Teeth (sharp)
    for(var t=-2;t<=2;t++){
      var tooth = new THREE.Mesh(new THREE.ConeBufferGeometry(0.018,0.06,4), new THREE.MeshBasicMaterial({color:0xccc5b0}));
      tooth.position.set(t*0.04,2.42,0.22); g.add(tooth);
    }

    // Eyes — large, white, alien
    var eyeL = new THREE.Mesh(new THREE.SphereBufferGeometry(0.06,10,8), eyeW);
    eyeL.position.set(-0.09,2.65,0.14); eyeL.scale.set(1,1.4,0.6); g.add(eyeL);
    var eyeR = new THREE.Mesh(new THREE.SphereBufferGeometry(0.06,10,8), eyeW);
    eyeR.position.set(0.09,2.65,0.14); eyeR.scale.set(1,1.4,0.6); g.add(eyeR);
    var pupilL = new THREE.Mesh(new THREE.SphereBufferGeometry(0.02,6,4), pupilM);
    pupilL.position.set(-0.09,2.65,0.19); g.add(pupilL);
    var pupilR = new THREE.Mesh(new THREE.SphereBufferGeometry(0.02,6,4), pupilM);
    pupilR.position.set(0.09,2.65,0.19); g.add(pupilR);

    // ── Torso (organic, tapered) ──
    var torso = new THREE.Mesh(new THREE.CylinderBufferGeometry(0.18,0.24,1.0,8), bodyMat);
    torso.position.set(0,1.85,0.02); torso.rotation.x=0.1; g.add(torso);
    var chest = new THREE.Mesh(new THREE.SphereBufferGeometry(0.26,10,8), bodyMat);
    chest.scale.set(1,0.7,0.8); chest.position.set(0,2.15,0.02); g.add(chest);
    var belly = new THREE.Mesh(new THREE.SphereBufferGeometry(0.22,8,6), bodyMat);
    belly.scale.set(0.9,0.6,0.75); belly.position.set(0,1.6,0.03); g.add(belly);

    // ── Shoulders ──
    var shoulderL = new THREE.Mesh(new THREE.SphereBufferGeometry(0.09,8,6), bodyMat);
    shoulderL.position.set(-0.3,2.05,0); g.add(shoulderL);
    var shoulderR = new THREE.Mesh(new THREE.SphereBufferGeometry(0.09,8,6), bodyMat);
    shoulderR.position.set(0.3,2.05,0); g.add(shoulderR);

    // ── Arms (very long, venom-style) ──
    var upperArmL = new THREE.Mesh(new THREE.CylinderBufferGeometry(0.04,0.055,0.65,6), bodyMat);
    upperArmL.position.set(-0.36,1.65,0.02); upperArmL.rotation.z=0.1; g.add(upperArmL);
    var upperArmR = new THREE.Mesh(new THREE.CylinderBufferGeometry(0.04,0.055,0.65,6), bodyMat);
    upperArmR.position.set(0.36,1.65,0.02); upperArmR.rotation.z=-0.1; g.add(upperArmR);
    var lowerArmL = new THREE.Mesh(new THREE.CylinderBufferGeometry(0.035,0.045,0.7,6), bodyMat);
    lowerArmL.position.set(-0.38,1.0,0.04); g.add(lowerArmL);
    var lowerArmR = new THREE.Mesh(new THREE.CylinderBufferGeometry(0.035,0.045,0.7,6), bodyMat);
    lowerArmR.position.set(0.38,1.0,0.04); g.add(lowerArmR);

    // Hands (large claws)
    var handL = new THREE.Mesh(new THREE.SphereBufferGeometry(0.06,6,4), bodyMat);
    handL.position.set(-0.38,0.55,0.06); g.add(handL);
    var handR = new THREE.Mesh(new THREE.SphereBufferGeometry(0.06,6,4), bodyMat);
    handR.position.set(0.38,0.55,0.06); g.add(handR);
    for(var f=0;f<4;f++){
      var clawL=new THREE.Mesh(new THREE.ConeBufferGeometry(0.012,0.14,4),tendrilMat);
      clawL.position.set(-0.42+f*0.02,0.44,0.1);clawL.rotation.x=0.5;g.add(clawL);
      var clawR=new THREE.Mesh(new THREE.ConeBufferGeometry(0.012,0.14,4),tendrilMat);
      clawR.position.set(0.34+f*0.02,0.44,0.1);clawR.rotation.x=0.5;g.add(clawR);
    }

    // ── Pelvis + Legs ──
    var pelvis = new THREE.Mesh(new THREE.SphereBufferGeometry(0.2,8,6), bodyMat);
    pelvis.scale.set(1,0.5,0.8); pelvis.position.set(0,1.25,0); g.add(pelvis);
    var thighL=new THREE.Mesh(new THREE.CylinderBufferGeometry(0.06,0.05,0.5,6),bodyMat);
    thighL.position.set(-0.1,0.95,0);g.add(thighL);
    var thighR=new THREE.Mesh(new THREE.CylinderBufferGeometry(0.06,0.05,0.5,6),bodyMat);
    thighR.position.set(0.1,0.95,0);g.add(thighR);
    var shinL=new THREE.Mesh(new THREE.CylinderBufferGeometry(0.045,0.04,0.48,6),bodyMat);
    shinL.position.set(-0.1,0.5,0.02);g.add(shinL);
    var shinR=new THREE.Mesh(new THREE.CylinderBufferGeometry(0.045,0.04,0.48,6),bodyMat);
    shinR.position.set(0.1,0.5,0.02);g.add(shinR);
    var footL=new THREE.Mesh(new THREE.BoxBufferGeometry(0.1,0.04,0.18),tendrilMat);
    footL.position.set(-0.1,0.04,0.05);g.add(footL);
    var footR=new THREE.Mesh(new THREE.BoxBufferGeometry(0.1,0.04,0.18),tendrilMat);
    footR.position.set(0.1,0.04,0.05);g.add(footR);

    // ── Tendrils (6 from back, venom-like) ──
    for(var ti=0;ti<6;ti++){
      var angle=(ti/6)*Math.PI*2-0.3;
      var tLen=0.6+Math.random()*0.5;
      var tendril=new THREE.Mesh(new THREE.CylinderBufferGeometry(0.008,0.025,tLen,5),tendrilMat);
      tendril.position.set(Math.sin(angle)*0.15,2.0+Math.random()*0.3,-0.2-Math.random()*0.15);
      tendril.rotation.x=-0.6+Math.random()*0.3;
      tendril.rotation.z=Math.sin(angle)*0.4;
      g.add(tendril);
    }

    // ── Spine ridges ──
    for(var ri=0;ri<5;ri++){
      var ridge=new THREE.Mesh(new THREE.ConeBufferGeometry(0.015,0.06,4),headMat);
      ridge.position.set(0,1.4+ri*0.18,-0.22);g.add(ridge);
    }

    g.scale.set(1.05,1.1,1.05);
    return {
      group:g, head:head, jaw:jaw, pupilL:pupilL, pupilR:pupilR,
      upperArmL:upperArmL, upperArmR:upperArmR, lowerArmL:lowerArmL, lowerArmR:lowerArmR,
      thighL:thighL, thighR:thighR, shinL:shinL, shinR:shinR
    };
  }

  function createEntity(x,z) {
    if(entity&&entity.mesh)scene.remove(entity.mesh);
    entityDrips=[];
    var parts=buildCreatureModel(false);
    entity={mesh:parts.group,head:parts.head,jaw:parts.jaw,pupilL:parts.pupilL,pupilR:parts.pupilR,
      upperArmL:parts.upperArmL,upperArmR:parts.upperArmR,lowerArmL:parts.lowerArmL,lowerArmR:parts.lowerArmR,
      thighL:parts.thighL,thighR:parts.thighR,shinL:parts.shinL,shinR:parts.shinR};

    // symbiote drips (thick black liquid)
    var dripMat=new THREE.MeshPhongMaterial({color:0x0a0a0a,emissive:0x020202,shininess:150,specular:0x444444,transparent:true,opacity:0.75});
    var dripSpots=[
      {x:-0.3,y:1.8,z:0.2},{x:0.35,y:1.5,z:0.18},{x:-0.12,y:2.1,z:0.22},{x:0.18,y:1.2,z:0.16},
      {x:-0.38,y:0.9,z:0.12},{x:0.0,y:2.3,z:0.2},{x:-0.2,y:0.65,z:0.14},{x:0.28,y:1.9,z:0.18},
      {x:-0.15,y:1.4,z:0.25},{x:0.22,y:0.8,z:0.2},{x:0.0,y:1.6,z:0.22},{x:-0.3,y:2.0,z:0.16},
    ];
    for(var di=0;di<dripSpots.length;di++){
      var ds=dripSpots[di],dLen=0.15+Math.random()*0.3,dW=0.015+Math.random()*0.03;
      var drip=new THREE.Mesh(new THREE.CylinderBufferGeometry(dW*0.4,dW,dLen,5),dripMat);
      drip.position.set(ds.x,ds.y,ds.z);entity.mesh.add(drip);
      entityDrips.push({mesh:drip,baseY:ds.y,speed:0.12+Math.random()*0.18,phase:Math.random()*6.28,origLen:dLen});
    }

    scene.add(entity.mesh);
    entityTarget.set(x,0,z);entityState="wander";entityTimer=4;
  }

  function removeEntity(){if(entity&&entity.mesh){scene.remove(entity.mesh);entity=null;entityDrips=[];}}

  // ─── Screamer ───────────────────────────────────────────
  function drawScreamerFace(ctx,w,h,t){
    ctx.fillStyle="#000";ctx.fillRect(0,0,w,h);
    var vg=ctx.createRadialGradient(w/2,h/2,h*0.1,w/2,h/2,h*0.7);vg.addColorStop(0,"#1a0505");vg.addColorStop(1,"#000");
    ctx.fillStyle=vg;ctx.fillRect(0,0,w,h);
    var sx=(Math.random()-0.5)*40,sy=(Math.random()-0.5)*40;
    var cx=w/2+sx,cy=h/2+sy-h*0.05,s=Math.min(w,h)*0.55;
    ctx.fillStyle="#0a0a0a";ctx.beginPath();ctx.ellipse(cx,cy,s*0.38,s*0.48,0,0,Math.PI*2);ctx.fill();
    ctx.fillStyle="#050505";ctx.beginPath();ctx.ellipse(cx-s*0.18,cy+s*0.05,s*0.12,s*0.16,0,0,Math.PI*2);ctx.fill();
    ctx.beginPath();ctx.ellipse(cx+s*0.18,cy+s*0.05,s*0.12,s*0.16,0,0,Math.PI*2);ctx.fill();
    var eo=0.85+Math.sin(t*40)*0.1;
    ctx.fillStyle="#ffffff";ctx.beginPath();ctx.ellipse(cx-s*0.14,cy-s*0.08,s*0.1,s*0.14*eo,0,0,Math.PI*2);ctx.fill();
    ctx.beginPath();ctx.ellipse(cx+s*0.14,cy-s*0.08,s*0.1,s*0.14*eo,0,0,Math.PI*2);ctx.fill();
    ctx.strokeStyle="rgba(160,20,20,0.8)";ctx.lineWidth=1.5;
    for(var v=0;v<6;v++){var side=v<3?-1:1,ex=cx+side*s*0.14,ey=cy-s*0.08;ctx.beginPath();ctx.moveTo(ex,ey);ctx.lineTo(ex+(Math.random()-0.5)*s*0.12,ey+(Math.random()-0.5)*s*0.12);ctx.stroke();}
    ctx.fillStyle="#020202";var px=Math.sin(t*25)*3;
    ctx.beginPath();ctx.arc(cx-s*0.14+px,cy-s*0.06,s*0.04,0,Math.PI*2);ctx.fill();
    ctx.beginPath();ctx.arc(cx+s*0.14+px,cy-s*0.06,s*0.04,0,Math.PI*2);ctx.fill();
    ctx.fillStyle="#050101";ctx.beginPath();ctx.ellipse(cx,cy+s*0.22,s*0.16,s*0.2+Math.sin(t*50)*s*0.03,0,0,Math.PI*2);ctx.fill();
    ctx.fillStyle="#ccc5b0";
    for(var i=-5;i<=5;i++){var tw=s*0.025,th=s*0.05+Math.random()*s*0.04;ctx.fillRect(cx+i*s*0.028-tw/2,cy+s*0.12,tw,th);ctx.fillRect(cx+i*s*0.028-tw/2,cy+s*0.28,tw,th*0.6);}
    ctx.fillStyle="rgba(255,0,0,"+(0.05+Math.random()*0.08)+")";for(i=0;i<20;i++)ctx.fillRect(0,Math.random()*h,w,2);
  }
  function playScreamSound(){
    if(!audioCtx)return;var t0=audioCtx.currentTime;
    function sl(f,tp,v,d,s){var o=audioCtx.createOscillator(),g=audioCtx.createGain(),fl=audioCtx.createBiquadFilter();o.type=tp;o.frequency.setValueAtTime(f,t0);if(s)o.frequency.exponentialRampToValueAtTime(s,t0+d);fl.type="bandpass";fl.frequency.value=f*1.5;fl.Q.value=0.8;g.gain.setValueAtTime(0.001,t0);g.gain.linearRampToValueAtTime(v,t0+0.02);g.gain.exponentialRampToValueAtTime(0.001,t0+d);o.connect(fl);fl.connect(g);g.connect(audioCtx.destination);o.start(t0);o.stop(t0+d+0.05);}
    sl(400,"sawtooth",0.22,1.4,120);sl(800,"square",0.1,1.2,200);sl(180,"sawtooth",0.18,1.5,60);sl(1200,"triangle",0.06,0.8,400);
    var n=Math.floor(audioCtx.sampleRate*1.2),buf=audioCtx.createBuffer(1,n,audioCtx.sampleRate),data=buf.getChannelData(0);
    for(var i=0;i<n;i++)data[i]=(Math.random()*2-1)*Math.exp(-i/(n*0.4));
    var src=audioCtx.createBufferSource();src.buffer=buf;var ng=audioCtx.createGain();ng.gain.value=0.25;var nf=audioCtx.createBiquadFilter();nf.type="highpass";nf.frequency.value=300;src.connect(nf);nf.connect(ng);ng.connect(audioCtx.destination);src.start(t0);
    var bm=audioCtx.createOscillator(),bg=audioCtx.createGain();bm.type="sine";bm.frequency.setValueAtTime(80,t0);bm.frequency.exponentialRampToValueAtTime(20,t0+0.4);bg.gain.setValueAtTime(0.35,t0);bg.gain.exponentialRampToValueAtTime(0.001,t0+0.45);bm.connect(bg);bg.connect(audioCtx.destination);bm.start(t0);bm.stop(t0+0.5);
  }
  function triggerScreamer(duration,onDone){
    if(screamerActive){if(onDone)onDone();return;}
    screamerActive=true;duration=duration||1.5;
    screamerCanvas.width=Math.min(window.innerWidth,960);screamerCanvas.height=Math.min(window.innerHeight,540);
    var ctx=screamerCanvas.getContext("2d");
    screamerEl.classList.remove("hidden");screamerEl.classList.add("active","flash");playScreamSound();
    var start=performance.now();
    function frame(now){var t=(now-start)/1000;drawScreamerFace(ctx,screamerCanvas.width,screamerCanvas.height,t);
      if(t<duration)requestAnimationFrame(frame);else{screamerEl.classList.remove("active","flash");screamerEl.classList.add("hidden");screamerActive=false;if(onDone)onDone();}}
    requestAnimationFrame(frame);
  }

  // ─── 3D Intro Bedroom ───────────────────────────────────
  function createSleepingPerson(skinColor, clothColor) {
    var fig = new THREE.Group();
    var skin = new THREE.MeshPhongMaterial({ color: skinColor, shininess: 20 });
    var cloth = new THREE.MeshPhongMaterial({ color: clothColor, shininess: 10 });
    var hair = new THREE.MeshPhongMaterial({ color: 0x1a1008 });
    // head
    var h = new THREE.Mesh(new THREE.SphereBufferGeometry(0.13,12,10), skin);
    h.position.set(0,0.08,0); fig.add(h);
    // hair cap
    var hc = new THREE.Mesh(new THREE.SphereBufferGeometry(0.135,12,10), hair);
    hc.scale.set(1,0.7,1); hc.position.set(0,0.1,-0.03); fig.add(hc);
    // closed eyes (thin lines)
    var eyeMat = new THREE.MeshBasicMaterial({color:0x3a3020});
    var eL=new THREE.Mesh(new THREE.BoxBufferGeometry(0.03,0.005,0.01),eyeMat);eL.position.set(-0.04,0.09,0.12);fig.add(eL);
    var eR=new THREE.Mesh(new THREE.BoxBufferGeometry(0.03,0.005,0.01),eyeMat);eR.position.set(0.04,0.09,0.12);fig.add(eR);
    // torso
    var torso=new THREE.Mesh(new THREE.BoxBufferGeometry(0.32,0.13,0.48),cloth);
    torso.position.set(0,0.02,0.35);fig.add(torso);
    // arms
    var armL=new THREE.Mesh(new THREE.CylinderBufferGeometry(0.028,0.025,0.42,6),cloth);
    armL.position.set(-0.2,0.02,0.35);armL.rotation.x=Math.PI/2;fig.add(armL);
    var armR=new THREE.Mesh(new THREE.CylinderBufferGeometry(0.028,0.025,0.42,6),cloth);
    armR.position.set(0.2,0.02,0.35);armR.rotation.x=Math.PI/2;fig.add(armR);
    // hands
    var handMat = skin;
    var hL=new THREE.Mesh(new THREE.SphereBufferGeometry(0.028,6,4),handMat);hL.position.set(-0.2,0.02,0.56);fig.add(hL);
    var hR=new THREE.Mesh(new THREE.SphereBufferGeometry(0.028,6,4),handMat);hR.position.set(0.2,0.02,0.56);fig.add(hR);
    // legs
    var legL=new THREE.Mesh(new THREE.CylinderBufferGeometry(0.038,0.032,0.52,6),cloth);
    legL.position.set(-0.08,0.01,0.72);legL.rotation.x=Math.PI/2;fig.add(legL);
    var legR=new THREE.Mesh(new THREE.CylinderBufferGeometry(0.038,0.032,0.52,6),cloth);
    legR.position.set(0.08,0.01,0.72);legR.rotation.x=Math.PI/2;fig.add(legR);
    return fig;
  }

  function initIntro3D(){
    var w=window.innerWidth,h=window.innerHeight;
    introScene3D=new THREE.Scene();
    introScene3D.background=new THREE.Color(0x040410);
    introScene3D.fog=new THREE.Fog(0x040410,4,18);
    introCamera3D=new THREE.PerspectiveCamera(55,w/h,0.1,30);
    introCamera3D.position.set(0.5,0.55,-0.6);
    introCamera3D.lookAt(1.5,1.8,-1.5);
    introRenderer3D=new THREE.WebGLRenderer({canvas:introCanvas,antialias:true});
    introRenderer3D.setSize(w,h);
    introRenderer3D.setPixelRatio(Math.min(window.devicePixelRatio||1,2));
    introRenderer3D.toneMapping=THREE.ACESFilmicToneMapping;
    introRenderer3D.toneMappingExposure=0.6;

    introScene3D.add(new THREE.AmbientLight(0x0a0a20,0.35));
    var moonP=new THREE.PointLight(0x5577bb,1.8,14);moonP.position.set(2.5,2.8,-1.8);introScene3D.add(moonP);
    var moonS=new THREE.SpotLight(0x5577bb,1.0,10,0.45,0.6);moonS.position.set(2.5,2.8,-2);moonS.target.position.set(0,0,1.5);introScene3D.add(moonS);introScene3D.add(moonS.target);

    // floor
    var floorM=new THREE.MeshPhongMaterial({color:0x2a2520,shininess:8});
    var fl=new THREE.Mesh(new THREE.PlaneBufferGeometry(7,5.5),floorM);fl.rotation.x=-Math.PI/2;introScene3D.add(fl);
    // walls
    var wM=new THREE.MeshPhongMaterial({color:0x181612,shininess:5});
    var bw=new THREE.Mesh(new THREE.PlaneBufferGeometry(7,3),wM);bw.position.set(0,1.5,-2.75);introScene3D.add(bw);
    var lw=new THREE.Mesh(new THREE.PlaneBufferGeometry(5.5,3),wM);lw.position.set(-3.5,1.5,0);lw.rotation.y=Math.PI/2;introScene3D.add(lw);
    var rw=new THREE.Mesh(new THREE.PlaneBufferGeometry(5.5,3),wM);rw.position.set(3.5,1.5,0);rw.rotation.y=-Math.PI/2;introScene3D.add(rw);
    // ceiling
    var cl=new THREE.Mesh(new THREE.PlaneBufferGeometry(7,5.5),new THREE.MeshPhongMaterial({color:0x141210}));cl.rotation.x=Math.PI/2;cl.position.y=3;introScene3D.add(cl);
    // window
    var fM=new THREE.MeshPhongMaterial({color:0x181c28});
    var wf=new THREE.Mesh(new THREE.BoxBufferGeometry(1.3,1.6,0.08),fM);wf.position.set(2.5,1.8,-2.7);introScene3D.add(wf);
    var glass=new THREE.Mesh(new THREE.PlaneBufferGeometry(1.1,1.4),new THREE.MeshPhongMaterial({color:0x151830,emissive:0x0a0c20,emissiveIntensity:0.3}));glass.position.set(2.5,1.8,-2.66);introScene3D.add(glass);
    // moon
    var moon=new THREE.Mesh(new THREE.CircleBufferGeometry(0.12,16),new THREE.MeshBasicMaterial({color:0xbbccee}));moon.position.set(2.7,2.3,-2.65);introScene3D.add(moon);
    // moonlight beam on floor
    var beam=new THREE.Mesh(new THREE.PlaneBufferGeometry(2,3),new THREE.MeshBasicMaterial({color:0x4466aa,transparent:true,opacity:0.06}));beam.rotation.x=-Math.PI/2;beam.position.set(2,0.02,0.5);introScene3D.add(beam);

    // Bed
    var bedFrame=new THREE.Mesh(new THREE.BoxBufferGeometry(1.9,0.22,2.3),new THREE.MeshPhongMaterial({color:0x3a2a18,shininess:15}));bedFrame.position.set(0,0.11,0);introScene3D.add(bedFrame);
    var mattress=new THREE.Mesh(new THREE.BoxBufferGeometry(1.8,0.1,2.2),new THREE.MeshPhongMaterial({color:0xd0c8b8,shininess:5}));mattress.position.set(0,0.27,0);introScene3D.add(mattress);
    var pillow=new THREE.Mesh(new THREE.BoxBufferGeometry(0.45,0.07,0.3),new THREE.MeshPhongMaterial({color:0xe0d8cc,shininess:5}));pillow.position.set(0,0.35,-0.75);introScene3D.add(pillow);
    var blanket=new THREE.Mesh(new THREE.BoxBufferGeometry(1.7,0.04,1.6),new THREE.MeshPhongMaterial({color:0x3a4a70,shininess:5}));blanket.position.set(0,0.34,0.15);introScene3D.add(blanket);

    // Sleeping person
    introFigureParts=createSleepingPerson(0x8a7a6a,0x222838);
    introFigureParts.position.set(0,0.32,-0.5);
    introScene3D.add(introFigureParts);

    // bedside table
    var table=new THREE.Mesh(new THREE.BoxBufferGeometry(0.35,0.3,0.3),new THREE.MeshPhongMaterial({color:0x2a2218,shininess:10}));table.position.set(1.2,0.15,-0.5);introScene3D.add(table);
    // alarm clock
    var ac=new THREE.Mesh(new THREE.SphereBufferGeometry(0.07,10,8),new THREE.MeshBasicMaterial({color:0x8a2020}));ac.position.set(1.2,0.38,-0.5);introScene3D.add(ac);
  }

  function animateIntro3D(){
    if(!introRenderer3D||!introScene3D||!introCamera3D)return;
    introAnimId=requestAnimationFrame(animateIntro3D);
    introTimer+=0.016;
    // subtle breathing
    if(introFigureParts){
      var br=1+Math.sin(introTimer*1.5)*0.015;
      introFigureParts.children[0].scale.y=br;
    }
    // slow camera pan
    var cx=0.5+Math.sin(introTimer*0.15)*0.3;
    introCamera3D.position.x=cx;
    introCamera3D.lookAt(1.2,1.5,-1);
    introRenderer3D.render(introScene3D,introCamera3D);
  }

  function disposeIntro3D(){
    if(introAnimId)cancelAnimationFrame(introAnimId);
    introAnimId=0;
    if(introRenderer3D){introRenderer3D.dispose();introRenderer3D=null;}
    introScene3D=null;introCamera3D=null;introFigureParts=null;
  }

  function startIntro(){
    introActive=true;introTimer=0;
    introScreen.classList.remove("hidden");blocker.style.display="none";
    initIntro3D();animateIntro3D();
    introOverlay.style.opacity="0";introText.style.opacity="0";
    introText.textContent="Ko'zlaringizni yuming...";
    setTimeout(function(){introText.style.opacity="1";},800);
    setTimeout(function(){introText.textContent="";introText.style.opacity="0";introOverlay.style.opacity="1";},3500);
    setTimeout(function(){
      introActive=false;
      introOverlay.style.opacity="0.9";
      introText.textContent="Davom etish uchun bosing...";
      introText.style.opacity="1";
      introUnlockHandler=function(){
        if(!introUnlockHandler)return;
        document.removeEventListener("keydown",introUnlockHandler);
        document.removeEventListener("click",introUnlockHandler);
        introUnlockHandler=null;
        disposeIntro3D();
        introScreen.classList.add("hidden");introText.style.opacity="0";
        initAudio();
        if(isMobile){
          blocker.style.display="none";hud.classList.remove("hidden");started=true;
          if(menuCreature)menuCreature.visible=false;
          document.getElementById("startBtn").classList.remove("hidden");
          document.getElementById("resumeBtn").classList.add("hidden");
          document.getElementById("mobile-controls").classList.remove("hidden");
          showMessage("Nam gilam... fluorescent shovqin...",4);
        }else{controls.lock();}
      };
      document.addEventListener("keydown",introUnlockHandler);
      document.addEventListener("click",introUnlockHandler);
    },5000);
  }

  // ─── Touch / Mobile Controls ────────────────────────────
  function initTouchControls(){
    if(!isMobile)return;
    document.body.classList.add("is-mobile");

    function getTouchById(id,list){for(var i=0;i<list.length;i++){if(list[i].identifier===id)return list[i];}return null;}

    document.addEventListener("touchstart",function(e){
      if(!started||!alive||won||screamerActive||paused)return;
      for(var i=0;i<e.changedTouches.length;i++){
        var t=e.changedTouches[i];var isLeft=t.clientX<window.innerWidth/2;
        if(isLeft&&touchMoveId===-1){
          touchMoveId=t.identifier;touchMoveStart.x=t.clientX;touchMoveStart.y=t.clientY;
          touchMoveCur.x=t.clientX;touchMoveCur.y=t.clientY;
          document.getElementById("joy-zone").classList.add("active");
          var k=document.getElementById("joy-knob");if(k){k.style.left="50%";k.style.top="50%";k.style.transform="translate(-50%,-50%)";}
        }else if(!isLeft&&touchLookId===-1){
          touchLookId=t.identifier;touchLookLast.x=t.clientX;touchLookLast.y=t.clientY;
        }
      }
    },{passive:false});

    document.addEventListener("touchmove",function(e){
      if(!started||!alive||won||screamerActive||paused)return;
      e.preventDefault();
      for(var i=0;i<e.changedTouches.length;i++){
        var t=e.changedTouches[i];
        if(t.identifier===touchMoveId){
          touchMoveCur.x=t.clientX;touchMoveCur.y=t.clientY;
          var dx=touchMoveCur.x-touchMoveStart.x,dy=touchMoveCur.y-touchMoveStart.y;
          var dist=Math.sqrt(dx*dx+dy*dy),maxD=50,clamp=Math.min(dist,maxD);
          var nx=dist>0.01?dx/dist:0,ny=dist>0.01?dy/dist:0;
          var k=document.getElementById("joy-knob");
          if(k){k.style.left=(50+nx*clamp/maxD*50)+"%";k.style.top=(50+ny*clamp/maxD*50)+"%";k.style.transform="translate(-50%,-50%)";}
          var norm=dist/maxD;
          move.f=ny<-JOYSTICK_DEAD;move.b=ny>JOYSTICK_DEAD;
          move.l=nx<-JOYSTICK_DEAD;move.r=nx>JOYSTICK_DEAD;
          if(norm>0.5)move.run=norm>0.7;
          else if(!move.b&&!move.f&&!move.l&&!move.r)move.run=false;
        }else if(t.identifier===touchLookId){
          var dx2=t.clientX-touchLookLast.x,dy2=t.clientY-touchLookLast.y;
          touchLookLast.x=t.clientX;touchLookLast.y=t.clientY;
          if(_yawObj&&_pitchObj){_yawObj.rotation.y-=dx2*0.005;_pitchObj.rotation.x-=dy2*0.005;_pitchObj.rotation.x=Math.max(-Math.PI/2,Math.min(Math.PI/2,_pitchObj.rotation.x));}
        }
      }
    },{passive:false});

    document.addEventListener("touchend",function(e){
      for(var i=0;i<e.changedTouches.length;i++){
        var t=e.changedTouches[i];
        if(t.identifier===touchMoveId){
          touchMoveId=-1;move.f=move.b=move.l=move.r=move.run=false;
          document.getElementById("joy-zone").classList.remove("active");
          var k=document.getElementById("joy-knob");if(k){k.style.left="50%";k.style.top="50%";k.style.transform="translate(-50%,-50%)";}
        }else if(t.identifier===touchLookId){touchLookId=-1;}
      }
    },{passive:false});

    document.addEventListener("touchcancel",function(e){
      touchMoveId=-1;touchLookId=-1;move.f=move.b=move.l=move.r=move.run=false;
      document.getElementById("joy-zone").classList.remove("active");
    },{passive:false});

    var jumpBtn=document.getElementById("btn-jump");
    var runBtn=document.getElementById("btn-run");
    var interactBtn=document.getElementById("btn-interact");
    var pauseBtn=document.getElementById("btn-pause");
    var resumeBtn=document.getElementById("resumeBtn");

    if(jumpBtn){jumpBtn.addEventListener("touchstart",function(e){e.preventDefault();if(onGround&&alive&&!screamerActive&&!paused){jumpVel=JUMP_VEL;onGround=false;}});}
    if(runBtn){
      runBtn.addEventListener("touchstart",function(e){e.preventDefault();if(!paused){move.run=true;runBtn.classList.add("pressed");}});
      runBtn.addEventListener("touchend",function(e){e.preventDefault();if(touchMoveId===-1)move.run=false;runBtn.classList.remove("pressed");});
      runBtn.addEventListener("touchcancel",function(){move.run=false;runBtn.classList.remove("pressed");});
    }
    if(interactBtn){interactBtn.addEventListener("touchstart",function(e){e.preventDefault();if(!paused)tryExit();});}
    if(pauseBtn){pauseBtn.addEventListener("touchstart",function(e){e.preventDefault();togglePause();});}
    if(resumeBtn){resumeBtn.addEventListener("click",function(){togglePause();});resumeBtn.addEventListener("touchend",function(e){e.preventDefault();togglePause();});}
  }

  function togglePause(){
    if(!alive||won||screamerActive)return;
    paused=!paused;
    if(paused){
      blocker.style.display="flex";hud.classList.add("hidden");
      document.getElementById("startBtn").classList.add("hidden");
      document.getElementById("resumeBtn").classList.remove("hidden");
      if(menuCreature)menuCreature.visible=true;
    }else{
      blocker.style.display="none";hud.classList.remove("hidden");
      document.getElementById("startBtn").classList.remove("hidden");
      document.getElementById("resumeBtn").classList.add("hidden");
      if(menuCreature)menuCreature.visible=false;
    }
  }

  // ─── 3D Morning Scene ───────────────────────────────────
  function initMorning3D(){
    var w=window.innerWidth,h=window.innerHeight;
    morningScene3D=new THREE.Scene();
    morningScene3D.background=new THREE.Color(0x87CEEB);
    morningScene3D.fog=new THREE.Fog(0x87CEEB,8,30);
    morningCamera3D=new THREE.PerspectiveCamera(50,w/h,0.1,30);
    morningCamera3D.position.set(-0.5,1.8,1.5);
    morningCamera3D.lookAt(0,0.5,-0.3);
    morningRenderer3D=new THREE.WebGLRenderer({canvas:morningCanvas,antialias:true});
    morningRenderer3D.setSize(w,h);
    morningRenderer3D.setPixelRatio(Math.min(window.devicePixelRatio||1,2));
    morningRenderer3D.toneMapping=THREE.ACESFilmicToneMapping;
    morningRenderer3D.toneMappingExposure=1.2;

    morningScene3D.add(new THREE.AmbientLight(0xfff5e0,0.6));
    var sun=new THREE.DirectionalLight(0xfff0cc,1.8);sun.position.set(3,5,-2);morningScene3D.add(sun);
    var fill=new THREE.DirectionalLight(0xaaccff,0.4);fill.position.set(-2,3,2);morningScene3D.add(fill);

    // floor
    var fl=new THREE.Mesh(new THREE.PlaneBufferGeometry(7,5.5),new THREE.MeshPhongMaterial({color:0x5a5040,shininess:10}));fl.rotation.x=-Math.PI/2;morningScene3D.add(fl);
    // walls
    var wM=new THREE.MeshPhongMaterial({color:0x9a9080,shininess:5});
    var bw=new THREE.Mesh(new THREE.PlaneBufferGeometry(7,3),wM);bw.position.set(0,1.5,-2.75);morningScene3D.add(bw);
    var lw=new THREE.Mesh(new THREE.PlaneBufferGeometry(5.5,3),wM);lw.position.set(-3.5,1.5,0);lw.rotation.y=Math.PI/2;morningScene3D.add(lw);
    var rw=new THREE.Mesh(new THREE.PlaneBufferGeometry(5.5,3),wM);rw.position.set(3.5,1.5,0);rw.rotation.y=-Math.PI/2;morningScene3D.add(rw);
    var cl=new THREE.Mesh(new THREE.PlaneBufferGeometry(7,5.5),new THREE.MeshPhongMaterial({color:0xd8d0c0}));cl.rotation.x=Math.PI/2;cl.position.y=3;morningScene3D.add(cl);

    // window with sunlight
    var wf=new THREE.Mesh(new THREE.BoxBufferGeometry(1.3,1.6,0.08),new THREE.MeshPhongMaterial({color:0x8a8070}));wf.position.set(2.5,1.8,-2.7);morningScene3D.add(wf);
    var glass=new THREE.Mesh(new THREE.PlaneBufferGeometry(1.1,1.4),new THREE.MeshPhongMaterial({color:0x88bbee,emissive:0x6699cc,emissiveIntensity:0.4}));glass.position.set(2.5,1.8,-2.66);morningScene3D.add(glass);
    // sunlight beam
    var beam=new THREE.Mesh(new THREE.PlaneBufferGeometry(2.5,3.5),new THREE.MeshBasicMaterial({color:0xffeecc,transparent:true,opacity:0.08}));beam.rotation.x=-Math.PI/2;beam.position.set(2,0.02,0.5);morningScene3D.add(beam);

    // Bed
    var bedFrame=new THREE.Mesh(new THREE.BoxBufferGeometry(1.9,0.22,2.3),new THREE.MeshPhongMaterial({color:0x6a5a48,shininess:15}));bedFrame.position.set(0,0.11,0);morningScene3D.add(bedFrame);
    var mattress=new THREE.Mesh(new THREE.BoxBufferGeometry(1.8,0.1,2.2),new THREE.MeshPhongMaterial({color:0xe8e0d0,shininess:5}));mattress.position.set(0,0.27,0);morningScene3D.add(mattress);
    var pillow=new THREE.Mesh(new THREE.BoxBufferGeometry(0.45,0.07,0.3),new THREE.MeshPhongMaterial({color:0xf0e8dc,shininess:5}));pillow.position.set(0,0.35,-0.75);morningScene3D.add(pillow);
    // messy blanket (pushed aside)
    var blanket=new THREE.Mesh(new THREE.BoxBufferGeometry(1.2,0.04,1.0),new THREE.MeshPhongMaterial({color:0x5a6a90,shininess:5}));blanket.position.set(0.3,0.34,0.5);blanket.rotation.y=0.2;morningScene3D.add(blanket);

    // Person sitting up
    var fig=createSleepingPerson(0x8a7a6a,0x222838);
    fig.position.set(0,0.32,-0.4);
    // tilt torso up slightly
    fig.children[3].rotation.x=-0.4;
    morningScene3D.add(fig);

    // bedside table + alarm
    var table=new THREE.Mesh(new THREE.BoxBufferGeometry(0.35,0.3,0.3),new THREE.MeshPhongMaterial({color:0x5a4a38,shininess:10}));table.position.set(1.2,0.15,-0.5);morningScene3D.add(table);
    var ac=new THREE.Mesh(new THREE.SphereBufferGeometry(0.07,10,8),new THREE.MeshBasicMaterial({color:0x20a040}));ac.position.set(1.2,0.38,-0.5);morningScene3D.add(ac);

    // dust particles
    var dustGeo=new THREE.BufferGeometry();
    var dustPos=new Float32Array(60*3);
    for(var i=0;i<60;i++){dustPos[i*3]=1+Math.random()*2;dustPos[i*3+1]=0.5+Math.random()*2;dustPos[i*3+2]=-1+Math.random()*2;}
    dustGeo.setAttribute("position",new THREE.BufferAttribute(dustPos,3));
    var dustMat=new THREE.PointsMaterial({color:0xffeecc,size:0.03,transparent:true,opacity:0.5});
    morningScene3D.add(new THREE.Points(dustGeo,dustMat));
  }

  function animateMorning3D(){
    if(!morningRenderer3D||!morningScene3D||!morningCamera3D)return;
    requestAnimationFrame(animateMorning3D);
    morningTimer+=0.016;
    morningCamera3D.position.x=-0.5+Math.sin(morningTimer*0.1)*0.2;
    morningCamera3D.lookAt(0,0.6,-0.3);
    morningRenderer3D.render(morningScene3D,morningCamera3D);
  }

  function disposeMorning3D(){
    if(morningRenderer3D){morningRenderer3D.dispose();morningRenderer3D=null;}
    morningScene3D=null;morningCamera3D=null;
  }

  function startMorningWakeUp(){
    morningActive=true;morningTimer=0;
    winScreen.classList.remove("hidden");
    initMorning3D();animateMorning3D();
    playMorningBirds();
  }

  // ─── Menu creature ──────────────────────────────────────
  function initMenuCreature(){
    var mc=document.getElementById("menu-canvas");if(!mc)return;
    menuScene=new THREE.Scene();menuScene.background=null;
    menuCamera=new THREE.PerspectiveCamera(45,window.innerWidth/window.innerHeight,0.1,50);
    menuCamera.position.set(0,1.8,5.5);menuCamera.lookAt(0,1.2,0);
    menuRenderer=new THREE.WebGLRenderer({canvas:mc,alpha:true,antialias:true});
    menuRenderer.setSize(window.innerWidth,window.innerHeight);
    menuRenderer.setPixelRatio(Math.min(window.devicePixelRatio||1,2));
    menuRenderer.setClearColor(0x000000,0);
    menuScene.add(new THREE.AmbientLight(0xffe8c0,1.6));
    var d1=new THREE.DirectionalLight(0xfff0dd,2.2);d1.position.set(3,5,4);menuScene.add(d1);
    var d2=new THREE.DirectionalLight(0x886644,1.2);d2.position.set(-2,3,-3);menuScene.add(d2);
    var d3=new THREE.DirectionalLight(0xffeedd,1.0);d3.position.set(0,2,5);menuScene.add(d3);
    var parts=buildCreatureModel(true);menuCreature=parts.group;menuCreature.position.set(0,0,0);menuScene.add(menuCreature);
    menuClock=new THREE.Clock();
    window.addEventListener("resize",function(){if(!menuCamera||!menuRenderer)return;menuCamera.aspect=window.innerWidth/window.innerHeight;menuCamera.updateProjectionMatrix();menuRenderer.setSize(window.innerWidth,window.innerHeight);});
  }
  function animateMenu(){
    requestAnimationFrame(animateMenu);
    if(!menuCreature||!menuRenderer)return;
    var t=menuClock?menuClock.getElapsedTime():0;
    menuCreature.rotation.y=t*0.25;
    // breathing
    var br=1+Math.sin(t*1.8)*0.02;
    menuCreature.scale.set(1.05*br,1.1,1.05*br);
    menuRenderer.render(menuScene,menuCamera);
  }

  // ─── Audio ──────────────────────────────────────────────
  function initAudio(){
    if(audioCtx)return;var AC=window.AudioContext||window.webkitAudioContext;if(!AC)return;audioCtx=new AC();
    var hO=audioCtx.createOscillator();hO.type="sawtooth";hO.frequency.value=60;
    var hF=audioCtx.createBiquadFilter();hF.type="lowpass";hF.frequency.value=200;
    humGain=audioCtx.createGain();humGain.gain.value=0.03;hO.connect(hF);hF.connect(humGain);humGain.connect(audioCtx.destination);hO.start();
    var bZ=audioCtx.createOscillator();bZ.type="square";bZ.frequency.value=120;
    buzzGain=audioCtx.createGain();buzzGain.gain.value=0.006;
    var bF=audioCtx.createBiquadFilter();bF.type="bandpass";bF.frequency.value=400;
    bZ.connect(bF);bF.connect(buzzGain);buzzGain.connect(audioCtx.destination);bZ.start();
  }
  function playFootstep(running){
    if(!audioCtx)return;var t=audioCtx.currentTime,o=audioCtx.createOscillator(),g=audioCtx.createGain(),f=audioCtx.createBiquadFilter();
    f.type="lowpass";f.frequency.value=400;o.type="triangle";o.frequency.value=running?80:60;
    g.gain.setValueAtTime(running?0.07:0.04,t);g.gain.exponentialRampToValueAtTime(0.001,t+0.1);o.connect(f);f.connect(g);g.connect(audioCtx.destination);o.start(t);o.stop(t+0.11);
  }
  function playSting(){if(!audioCtx)return;var t=audioCtx.currentTime,o=audioCtx.createOscillator(),g=audioCtx.createGain();o.type="sawtooth";o.frequency.setValueAtTime(200,t);o.frequency.exponentialRampToValueAtTime(45,t+0.9);g.gain.setValueAtTime(0.1,t);g.gain.exponentialRampToValueAtTime(0.001,t+0.9);o.connect(g);g.connect(audioCtx.destination);o.start(t);o.stop(t+0.95);}
  function playHeartbeat(){if(!audioCtx)return;var t=audioCtx.currentTime;for(var i=0;i<2;i++){var o=audioCtx.createOscillator(),g=audioCtx.createGain();o.frequency.value=45;o.type="sine";var s=t+i*0.18;g.gain.setValueAtTime(0.001,s);g.gain.linearRampToValueAtTime(0.12,s+0.03);g.gain.exponentialRampToValueAtTime(0.001,s+0.14);o.connect(g);g.connect(audioCtx.destination);o.start(s);o.stop(s+0.15);}}
  function playMorningBirds(){if(!audioCtx)return;var t0=audioCtx.currentTime;function bird(f,s,d){var o=audioCtx.createOscillator(),g=audioCtx.createGain();o.type="sine";o.frequency.setValueAtTime(f,t0+s);o.frequency.exponentialRampToValueAtTime(f*1.5,t0+s+d*0.3);o.frequency.exponentialRampToValueAtTime(f*0.8,t0+s+d);g.gain.setValueAtTime(0.001,t0+s);g.gain.linearRampToValueAtTime(0.04,t0+s+0.05);g.gain.exponentialRampToValueAtTime(0.001,t0+s+d);o.connect(g);g.connect(audioCtx.destination);o.start(t0+s);o.stop(t0+s+d+0.05);}
    bird(2200,0.5,0.15);bird(2600,0.8,0.12);bird(2000,1.5,0.18);bird(2800,2.2,0.1);bird(2400,3.0,0.14);bird(1900,3.8,0.16);
  }

  // ─── Light pool ─────────────────────────────────────────
  function createLightPool(){dynamicLights=[];for(var i=0;i<MAX_LIGHTS;i++){var L=new THREE.PointLight(0xfff2cc,0,LIGHT_RANGE,1.5);scene.add(L);dynamicLights.push({light:L,base:1.25,phase:Math.random()*6.28});}}
  function assignLightsNearPlayer(px,pz){var scored=[];for(var i=0;i<fixturePositions.length;i++){var dx=fixturePositions[i].x-px,dz=fixturePositions[i].z-pz,d2=dx*dx+dz*dz;if(d2<RENDER_DIST*RENDER_DIST)scored.push({i:i,d2:d2});}scored.sort(function(a,b){return a.d2-b.d2;});for(i=0;i<dynamicLights.length;i++){var L=dynamicLights[i];if(i<scored.length){var f=fixturePositions[scored[i].i];L.light.position.set(f.x,WALL_H-0.35,f.z);L.light.intensity=L.base;L.light.visible=true;}else{L.light.intensity=0;L.light.visible=false;}}}
  function updateLightFlicker(){var t=clock.elapsedTime;for(var i=0;i<dynamicLights.length;i++){var L=dynamicLights[i];if(!L.light.visible)continue;var inten=L.base*(0.88+0.12*Math.sin(t*2.2+L.phase));if(Math.random()<0.012)inten*=0.2+Math.random()*0.35;L.light.intensity=inten;}if(buzzGain)buzzGain.gain.value=0.005+Math.random()*0.005;}

  // ─── Physics ────────────────────────────────────────────
  function collideMove(pos,dx,dz,r){r=r||0.35;var nx=pos.x+dx,nz=pos.z+dz;if(isNaN(nx)||isNaN(nz))return;if(!blocked(nx,pos.z,r))pos.x=nx;if(!blocked(pos.x,nz,r))pos.z=nz;}
  function blocked(x,z,r){return isWall(x-r,z-r)||isWall(x+r,z-r)||isWall(x-r,z+r)||isWall(x+r,z+r)||isWall(x,z);}
  function hasLineOfSight(from,to){var dist=from.distanceTo(to),steps=Math.ceil(dist/0.55);for(var i=1;i<steps;i++){var t=i/steps;if(isWall(from.x+(to.x-from.x)*t,from.z+(to.z-from.z)*t))return false;}return true;}
  function pickWanderTarget(){if(!openList.length)return;var c=openList[(Math.random()*openList.length)|0];entityTarget.set(c.wx,0,c.wz);}

  // ─── Entity AI (2-encounter) ────────────────────────────
  function updateEntity(dt,playerPos){
    if(!alive||screamerActive)return;
    if(respawnPending){
      respawnTimer-=dt;
      if(respawnTimer<=0){
        respawnPending=false;
        var far=[];
        for(var i=0;i<openList.length;i++){var c=openList[i];var d=Math.abs(c.wx-playerPos.x)+Math.abs(c.wz-playerPos.z);if(d>22)far.push(c);}
        var sp=far.length?far[(Math.random()*far.length)|0]:openList[(Math.random()*openList.length)|0];
        createEntity(sp.wx,sp.wz);
      }
      return;
    }
    if(!entity)return;

    var epos=entity.mesh.position,dist=epos.distanceTo(playerPos),los=dist<20&&hasLineOfSight(epos,playerPos);
    if(los&&dist<18){if(entityState!=="chase"){playSting();showMessage("U sizni ko'rdi...");}entityState="chase";lastKnown.copy(playerPos);entityTimer=4.5;}
    else if(entityState==="chase"){entityTimer-=dt;if(entityTimer<=0){entityState="lost";entityTimer=3;pickWanderTarget();}}
    else if(entityState==="lost"){entityTimer-=dt;if(entityTimer<=0)entityState="wander";}

    // 1ST ENCOUNTER: screamer + creature teleports far
    if(encounterCount===0&&entityState==="chase"&&dist<3.5&&los){
      encounterCount=1;
      triggerScreamer(1.2,function(){
        removeEntity();
        showMessage("U qayerga yo'q bo'ldi?.. Ko'zni oching!",3);
        respawnPending=true;respawnTimer=12+Math.random()*8;
      });
      return;
    }
    // 2ND ENCOUNTER: kill
    if(encounterCount>=1&&dist<1.15&&alive){die();return;}

    var speed=entityState==="chase"?ENTITY_CHASE:ENTITY_SPEED;
    var target=entityState==="chase"?lastKnown:entityTarget;
    if(entityState!=="chase"&&epos.distanceTo(entityTarget)<1.5)pickWanderTarget();
    var dir=tmpV.set(target.x-epos.x,0,target.z-epos.z);
    if(dir.lengthSq()>0.01){dir.normalize();collideMove(epos,dir.x*speed*dt,dir.z*speed*dt,0.4);entity.mesh.rotation.y=Math.atan2(dir.x,dir.z);}

    // walk animation
    if(dist<28){var chase=entityState==="chase",swing=Math.sin(clock.elapsedTime*(chase?11:5.5))*(chase?0.55:0.35);
      entity.thighL.rotation.x=swing;entity.thighR.rotation.x=-swing;
      entity.shinL.rotation.x=Math.max(0,-swing*0.5);entity.shinR.rotation.x=Math.max(0,swing*0.5);
      entity.upperArmL.rotation.x=-swing*0.9;entity.upperArmR.rotation.x=swing*0.9;
      entity.lowerArmL.rotation.x=-swing*0.4;entity.lowerArmR.rotation.x=swing*0.4;
      if(dist<8)entity.jaw.rotation.x=0.25+Math.abs(Math.sin(clock.elapsedTime*14))*0.35;
      else entity.jaw.rotation.x=0.3;
      if(los&&dist<15){var look=Math.sin(clock.elapsedTime*3)*0.01;entity.pupilL.position.x=-0.09+look;entity.pupilR.position.x=0.09+look;}
    }
    // breathing
    var br=1+Math.sin(clock.elapsedTime*1.8)*0.02;entity.mesh.scale.set(1.05*br,1.1,1.05*br);

    // drips
    if(entityDrips.length>0){var et=clock.elapsedTime;for(var di=0;di<entityDrips.length;di++){var dd=entityDrips[di],dripT=((et*dd.speed+dd.phase)%1.0);dd.mesh.position.y=dd.baseY-dripT*0.6;dd.mesh.scale.y=1.0+dripT*1.5;dd.mesh.material.opacity=0.75*(1.0-dripT*0.5);}}

    if(dist<12){proximityEl.textContent=dist<5?"!!! YAQIN !!!":"nima-dir yaqinlashmoqda...";proximityEl.classList.add("show");heartbeatTimer-=dt;if(heartbeatTimer<=0){playHeartbeat();heartbeatTimer=dist<5?0.65:1.15;}sanity=Math.max(0,sanity-dt*(dist<5?9:3.5));}else{proximityEl.classList.remove("show");}
  }

  function showMessage(text,dur){messageEl.textContent=text;messageEl.classList.add("show");msgTimer=dur===undefined?3:dur;}

  function die(){if(!alive)return;alive=false;controls.unlock();hud.classList.add("hidden");if(isMobile)document.getElementById("mobile-controls").classList.add("hidden");if(humGain)humGain.gain.value=0.005;triggerScreamer(1.6,function(){removeEntity();deathScreen.classList.remove("hidden");});}

  function win(){won=true;alive=false;controls.unlock();hud.classList.add("hidden");if(isMobile)document.getElementById("mobile-controls").classList.add("hidden");if(humGain)humGain.gain.value=0.008;startMorningWakeUp();}

  // ─── Init ───────────────────────────────────────────────
  function init(){
    scene=new THREE.Scene();scene.background=new THREE.Color(0x1a1810);scene.fog=new THREE.FogExp2(0x1c1a12,0.055);
    camera=new THREE.PerspectiveCamera(75,window.innerWidth/window.innerHeight,0.12,RENDER_DIST);
    renderer=new THREE.WebGLRenderer({antialias:true,powerPreference:"high-performance"});
    renderer.setSize(window.innerWidth,window.innerHeight);renderer.setPixelRatio(Math.min(window.devicePixelRatio||1,1.5));
    renderer.shadowMap.enabled=false;
    if(renderer.outputEncoding!==undefined)renderer.outputEncoding=THREE.sRGBEncoding;
    if(THREE.ACESFilmicToneMapping!==undefined){renderer.toneMapping=THREE.ACESFilmicToneMapping;renderer.toneMappingExposure=1.05;}
    document.body.appendChild(renderer.domElement);renderer.domElement.classList.add("game-canvas");

    var maxAniso=renderer.capabilities.getMaxAnisotropy?renderer.capabilities.getMaxAnisotropy():4;
    var texs=getTextures();texs.wall.anisotropy=maxAniso;texs.floor.anisotropy=maxAniso;texs.ceil.anisotropy=maxAniso;

    controls=new PointerLockControls(camera,document.body);scene.add(controls.getObject());
    _yawObj=controls.getObject();_pitchObj=_yawObj.children[0];
    scene.add(new THREE.AmbientLight(0x5a4e30,0.55));
    scene.add(new THREE.HemisphereLight(0xfff5d0,0x3a3020,0.32));

    createLightPool();buildLevel();
    var sp=cellToWorld(1,1);controls.getObject().position.set(sp.x,PLAYER_H,sp.z);assignLightsNearPlayer(sp.x,sp.z);

    startBtn.addEventListener("click",function(){initAudio();startIntro();});

    controls.addEventListener("lock",function(){
      blocker.style.display="none";introScreen.classList.add("hidden");
      hud.classList.remove("hidden");deathScreen.classList.add("hidden");winScreen.classList.add("hidden");
      morningActive=false;started=true;
      if(menuCreature)menuCreature.visible=false;
      if(audioCtx&&audioCtx.state==="suspended")audioCtx.resume();
      showMessage("Nam gilam... fluorescent shovqin...",4);
    });
    controls.addEventListener("unlock",function(){
      if(!isMobile&&alive&&!won&&!screamerActive){blocker.style.display="flex";hud.classList.add("hidden");if(menuCreature)menuCreature.visible=true;}
    });

    document.addEventListener("keydown",onKeyDown);document.addEventListener("keyup",onKeyUp);
    window.addEventListener("resize",onResize);
    restartBtn.addEventListener("click",restart);winRestartBtn.addEventListener("click",restart);

    if(isMobile)initTouchControls();
    initMenuCreature();animateMenu();animate();
  }

  function restart(){
    if(introUnlockHandler){document.removeEventListener("keydown",introUnlockHandler);document.removeEventListener("click",introUnlockHandler);introUnlockHandler=null;}
    disposeIntro3D();disposeMorning3D();
    removeEntity();buildLevel();
    var sp=cellToWorld(1,1);controls.getObject().position.set(sp.x,PLAYER_H,sp.z);assignLightsNearPlayer(sp.x,sp.z);
    stamina=100;sanity=100;alive=true;won=false;entityState="wander";encounterCount=0;respawnPending=false;respawnTimer=0;
    jumpVel=0;onGround=true;
    deathScreen.classList.add("hidden");winScreen.classList.add("hidden");introScreen.classList.add("hidden");
    morningActive=false;morningTimer=0;
    screamerEl.classList.add("hidden");screamerEl.classList.remove("active","flash");screamerActive=false;
    if(isMobile){
      paused=false;
      blocker.style.display="flex";hud.classList.add("hidden");
      deathScreen.classList.add("hidden");winScreen.classList.add("hidden");
      document.getElementById("startBtn").classList.remove("hidden");
      document.getElementById("resumeBtn").classList.add("hidden");
      document.getElementById("mobile-controls").classList.add("hidden");
      if(menuCreature)menuCreature.visible=true;
      if(humGain)humGain.gain.value=0.03;initAudio();
    }else{
      if(humGain)humGain.gain.value=0.03;initAudio();controls.lock();
    }
  }

  function onKeyDown(e){
    switch(e.code){
      case"KeyW":case"ArrowUp":move.f=true;break;
      case"KeyS":case"ArrowDown":move.b=true;break;
      case"KeyA":case"ArrowLeft":move.l=true;break;
      case"KeyD":case"ArrowRight":move.r=true;break;
      case"ShiftLeft":case"ShiftRight":move.run=true;break;
      case"Space":if(onGround&&alive&&!screamerActive){jumpVel=JUMP_VEL;onGround=false;}break;
      case"KeyE":tryExit();break;
    }
  }
  function onKeyUp(e){
    switch(e.code){
      case"KeyW":case"ArrowUp":move.f=false;break;
      case"KeyS":case"ArrowDown":move.b=false;break;
      case"KeyA":case"ArrowLeft":move.l=false;break;
      case"KeyD":case"ArrowRight":move.r=false;break;
      case"ShiftLeft":case"ShiftRight":move.run=false;break;
    }
  }
  function tryExit(){
    if(!alive)return;
    var pPos=controls.getObject().position;
    for(var i=0;i<exitHoles.length;i++){var dx=pPos.x-exitHoles[i].x,dz=pPos.z-exitHoles[i].z;if(Math.abs(dx)<CELL*0.35&&Math.abs(dz)<CELL*0.35){win();return;}}
    showMessage("Bu yerda hech narsa yo'q...",2);
  }
  function onResize(){camera.aspect=window.innerWidth/window.innerHeight;camera.updateProjectionMatrix();renderer.setSize(window.innerWidth,window.innerHeight);}

  function animate(){
    requestAnimationFrame(animate);
    var dt=Math.min(clock.getDelta(),0.05);
    if((controls.isLocked||isMobile)&&alive&&!screamerActive&&!paused){
      updatePlayer(dt);updateEntity(dt,controls.getObject().position);
      lightAssignTimer-=dt;if(lightAssignTimer<=0){var p=controls.getObject().position;assignLightsNearPlayer(p.x,p.z);lightAssignTimer=0.2;}
      updateLightFlicker();
      var fear=1-sanity/100;scene.fog.density=0.05+fear*0.035;staticEl.style.opacity=fear>0.35?String(fear*0.22):"0";
    }else if(started&&!screamerActive){updateLightFlicker();}
    if(exitHoles.length>0)updateExitHoles();
    if(morningActive)updateMorningMsg(dt);
    if(msgTimer>0){msgTimer-=dt;if(msgTimer<=0)messageEl.classList.remove("show");}
    renderer.render(scene,camera);
  }

  function updateExitHoles(){
    var t=clock.elapsedTime;
    for(var i=0;i<holeLights.length;i++){
      holeLights[i].intensity=0.25+Math.sin(t*2.5+i*0.8)*0.15;
    }
  }
  function updateMorningMsg(dt){}

  function updatePlayer(dt){
    var obj=controls.getObject();
    if(isNaN(obj.position.x)||isNaN(obj.position.z)){var sp=cellToWorld(1,1);obj.position.set(sp.x,PLAYER_H,sp.z);}
    var moving=move.f||move.b||move.l||move.r;
    var running=move.run&&stamina>0&&moving;
    var speed=(running?RUN_SPEED:WALK_SPEED)*dt;
    if(running)stamina=Math.max(0,stamina-22*dt);else stamina=Math.min(100,stamina+12*dt);

    var yaw=obj.rotation.y;
    var fx=-Math.sin(yaw),fz=-Math.cos(yaw),rx=Math.cos(yaw),rz=-Math.sin(yaw);
    var dx=0,dz=0;
    if(move.f){dx+=fx;dz+=fz;}if(move.b){dx-=fx;dz-=fz;}
    if(move.l){dx-=rx;dz-=rz;}if(move.r){dx+=rx;dz+=rz;}

    if(moving){var len=Math.sqrt(dx*dx+dz*dz);if(len>0.001)collideMove(obj.position,(dx/len)*speed,(dz/len)*speed,0.35);footTimer-=dt;if(footTimer<=0){playFootstep(running);footTimer=running?0.28:0.45;}}

    // jump physics
    if(!onGround){
      jumpVel-=GRAVITY*dt;obj.position.y+=jumpVel*dt;
      // win check — falling into a hole (before ground snap)
      if(jumpVel<0&&obj.position.y<PLAYER_H-0.4&&exitHoles.length>0){
        for(var hi=0;hi<exitHoles.length;hi++){
          var hdx=obj.position.x-exitHoles[hi].x,hdz=obj.position.z-exitHoles[hi].z;
          if(Math.abs(hdx)<CELL*0.32&&Math.abs(hdz)<CELL*0.32){win();return;}
        }
      }
      if(obj.position.y<=PLAYER_H){obj.position.y=PLAYER_H;jumpVel=0;onGround=true;}
    }
    // head bob
    if(moving&&onGround){obj.position.y=PLAYER_H+Math.sin(clock.elapsedTime*(running?14:9))*(running?0.035:0.018);}
    else if(onGround){obj.position.y+=(PLAYER_H-obj.position.y)*Math.min(1,5*dt);}

    // proximity hint to holes
    if(exitHoles.length>0&&alive){
      for(var j=0;j<exitHoles.length;j++){
        var hx=obj.position.x-exitHoles[j].x,hz=obj.position.z-exitHoles[j].z;
        if(Math.abs(hx)<CELL*1.5&&Math.abs(hz)<CELL*1.5){showMessage("Teshikka yaqin! Space bilan sakrab tushing!",1.5);break;}
      }
    }

    if(obj.position.distanceTo(cellToWorld(1,1))<1){} // at start
    if(entity&&entity.mesh&&entity.mesh.position.distanceTo(obj.position)>15){sanity=Math.min(100,sanity+2*dt);}

    staminaFill.style.width=stamina+"%";sanityFill.style.width=sanity+"%";
    sanityFill.style.background=sanity<30?"#a04040":sanity<60?"#8a7a50":"#6a7a9a";
  }

  init();
})();
