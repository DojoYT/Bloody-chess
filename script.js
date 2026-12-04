const G={k:'♚',q:'♛',r:'♜',b:'♝',n:'♞',p:'♟\uFE0E'},V={p:1,n:3,b:3,r:5,q:9,k:100},N={p:'pawn',n:'knight',b:'bishop',r:'rook',q:'queen',k:'king'};
const VERBS=['obliterates','detonates','splatters','blows apart','reduces to gristle','butchers','annihilates','tears through','erupts through','pulps','carves up','guts','vaporizes','shreds','executes','liquefies','rips apart','ends'];
const D={n:[[1,2],[2,1],[-1,2],[-2,1],[1,-2],[2,-1],[-1,-2],[-2,-1]],b:[[1,1],[1,-1],[-1,1],[-1,-1]],r:[[1,0],[-1,0],[0,1],[0,-1]]};
D.q=D.b.concat(D.r);D.k=D.q;
const isW=p=>p<'a',$=s=>document.querySelector(s),wrap=$('#wrap'),bg=$('#bg'),fx=$('#fx'),grid=$('#grid');
function init(){const b=Array(64).fill(''),k='rnbqkbnr';for(let c=0;c<8;c++){b[c]=k[c];b[8+c]='p';b[48+c]='P';b[56+c]=k[c].toUpperCase()}return{b,w:true,ep:-1,c:'KQkq'}}
function att(b,s,w){const r=s>>3,c=s&7,pr=r+(w?1:-1);
 for(const dc of[-1,1]){const cc=c+dc;if(pr>=0&&pr<8&&cc>=0&&cc<8&&b[pr*8+cc]==(w?'P':'p'))return 1}
 for(const[dc,dr]of D.n){const rr=r+dr,cc=c+dc;if(rr>=0&&rr<8&&cc>=0&&cc<8&&b[rr*8+cc]==(w?'N':'n'))return 1}
 for(const[dc,dr]of D.q){let rr=r+dr,cc=c+dc,first=1;while(rr>=0&&rr<8&&cc>=0&&cc<8){const p=b[rr*8+cc];if(p){if(isW(p)==w){const t=p.toLowerCase(),o=!dc||!dr;if(t=='q'||(o&&t=='r')||(!o&&t=='b')||(first&&t=='k'))return 1}break}first=0;rr+=dr;cc+=dc}}
 return 0}
function pseudo(b,w,st){const m=[];for(let i=0;i<64;i++){const p=b[i];if(!p||isW(p)!==w)continue;const t=p.toLowerCase(),r=i>>3,c=i&7;
 if(t=='p'){const d=w?-1:1,sr=w?6:1,pr=w?0:7,f=i+d*8,pm=(a,z)=>{const o={f:a,t:z};if((z>>3)==pr)o.pr=1;m.push(o)};
  if(!b[f]){pm(i,f);if(r==sr&&!b[f+d*8])m.push({f:i,t:f+d*8})}
  for(const dc of[-1,1]){const cc=c+dc;if(cc<0||cc>7)continue;const q=f+dc;if(b[q]){if(isW(b[q])!==w)pm(i,q)}else if(q==st.ep)m.push({f:i,t:q,ep:1})}
 }else{const sl=t=='b'||t=='r'||t=='q';for(const[dc,dr]of D[t]){let rr=r+dr,cc=c+dc;while(rr>=0&&rr<8&&cc>=0&&cc<8){const q=rr*8+cc;if(!b[q])m.push({f:i,t:q});else{if(isW(b[q])!==w)m.push({f:i,t:q});break}if(!sl)break;rr+=dr;cc+=dc}}
  if(t=='k'){const row=w?56:0;if(i==row+4&&!att(b,i,!w)){
   if(st.c.includes(w?'K':'k')&&!b[row+5]&&!b[row+6]&&b[row+7]==(w?'R':'r')&&!att(b,row+5,!w)&&!att(b,row+6,!w))m.push({f:i,t:row+6,cs:1});
   if(st.c.includes(w?'Q':'q')&&!b[row+1]&&!b[row+2]&&!b[row+3]&&b[row]==(w?'R':'r')&&!att(b,row+3,!w)&&!att(b,row+2,!w))m.push({f:i,t:row+2,cs:1})}}}}
 return m}
function make(st,m){const b=st.b.slice(),p=b[m.f],w=isW(p);let c=st.c,ep=-1;
 if(m.ep)b[(m.f>>3)*8+(m.t&7)]='';
 b[m.t]=p;b[m.f]='';if(m.pr)b[m.t]=w?'Q':'q';
 if(m.cs){const row=m.t&~7;if((m.t&7)==6){b[row+5]=b[row+7];b[row+7]=''}else{b[row+3]=b[row];b[row]=''}}
 if(p.toLowerCase()=='p'&&Math.abs(m.t-m.f)==16)ep=(m.f+m.t)/2;
 for(const s of[m.f,m.t]){if(s==60)c=c.replace(/[KQ]/g,'');if(s==4)c=c.replace(/[kq]/g,'');if(s==63)c=c.replace('K','');if(s==56)c=c.replace('Q','');if(s==7)c=c.replace('k','');if(s==0)c=c.replace('q','')}
 return{b,w:!st.w,ep,c}}
const legal=st=>pseudo(st.b,st.w,st).filter(m=>{const n=make(st,m);return!att(n.b,n.b.indexOf(st.w?'K':'k'),!st.w)});

let st,sel,moves,last,over,msg,cells=[],hist=[],am=null,intro=0,cpuT,busy=0,vw=null;
for(let i=0;i<64;i++){const d=document.createElement('div');d.className='sq';d.onclick=()=>click(i);grid.appendChild(d);cells.push(d)}
function reset(){if(busy)return;clearTimeout(cpuT);hist=[];am=null;intro=1;st=init();sel=null;moves=[];last=[];over=0;P.length=0;stains.length=0;tn=0;dirty=1;msg='White to move.';render()}
function render(){const ks=st.b.indexOf(st.w?'K':'k'),ic=ks>=0&&att(st.b,ks,!st.w);
 cells.forEach((el,i)=>{const p=(vw||st).b[i];el.className='sq'+(i==sel?' sel':'')+(last.includes(i)?' last':'')+(moves.some(m=>m.t==i)?(p?' mv cap':' mv'):'')+(ic&&ks==i?' chk':'');
  const a=am&&am.t==i?(am.v?' slam':' slide'):'',sty=a?` style="--dx:calc(var(--S)/8*${(am.f&7)-(am.t&7)});--dy:calc(var(--S)/8*${(am.f>>3)-(am.t>>3)})"`:intro&&p?` style="--d:${i*9}ms"`:'';
  const gh=am&&am.v&&am.vs==i?`<span class="${isW(am.v)?'w':'b'} ghost">${G[am.v.toLowerCase()]}</span>`:'';
  el.innerHTML=gh+(p?`<span class="${isW(p)?'w':'b'}${a||(intro?' pop':'')}"${sty}>${G[p.toLowerCase()]}<i>${WP[p.toLowerCase()]}</i></span>`:'')});
 am=null;intro=0;
 const mel=$('#msg');if(mel.textContent!=msg){mel.textContent=msg;mel.classList.remove('n');void mel.offsetWidth;mel.classList.add('n')}
 $('#ub').disabled=busy||!hist.length;$('#nb').disabled=busy}
function click(i){if(over||busy||($('#cpu').checked&&!st.w))return;const p=st.b[i];
 if(sel!=null){const m=moves.find(m=>m.t==i);if(m)return play(m)}
 if(p&&isW(p)==st.w){sel=i;moves=legal(st).filter(m=>m.f==i)}else{sel=null;moves=[]}render()}
async function play(m){const a=st.b[m.f],vs=m.ep?(m.f>>3)*8+(m.t&7):m.t,v=st.b[vs],old=st,cin=$('#cin').checked;let kill='';
 hist.push({st,last,msg,over,m});tn++;dirty=1;st=make(st,m);last=[m.f,m.t];sel=null;moves=[];
 if(v)kill=`${isW(a)?'White':'Black'} ${N[a.toLowerCase()]} ${pick('v',VERBS)} the ${isW(v)?'white':'black'} ${N[v.toLowerCase()]} with its ${NAMEW[a.toLowerCase()]}. `;
 const L=legal(st),ks=st.b.indexOf(st.w?'K':'k'),chk=att(st.b,ks,!st.w);
 const nm=kill+(L.length?(st.w?'White':'Black')+' to move.'+(chk?' Check.':''):chk?`Checkmate. ${st.w?'Black':'White'} wins.`:'Stalemate.');
 over=L.length?0:1;
 if(v&&cin){busy=1;vw=old;am=null;render();await scene(m.f,vs,v,a,old);vw=null;busy=0}
 am=cin?{f:m.f,t:m.t}:{f:m.f,t:m.t,v,vs};
 if(v&&!cin)setTimeout(()=>gore(vs,v,false),190);
 msg=nm;
 if(over&&chk){const ms=st;setTimeout(async()=>{if(st!==ms||busy)return;const kp=st.b[ks];busy=1;const h={...st,b:st.b.slice()};h.b[ks]='';vw=h;render();await kingDeath(ks,kp);st.b[ks]='';vw=null;busy=0;render()},650)}
 render();if(!over&&$('#cpu').checked&&!st.w)cpuT=setTimeout(cpuMove,700)}
function cpuMove(){if(over||busy)return;let best,bs=-1e9;for(const m of legal(st)){const n=make(st,m),cp=st.b[m.t]||(m.ep?'p':'');let s=(cp?V[cp.toLowerCase()]:0)+(m.pr?8:0),w=0;
 for(const r of pseudo(n.b,n.w,n)){const x=n.b[r.t]||(r.ep?'p':'');if(x)w=Math.max(w,V[x.toLowerCase()])}
 s+=Math.random()*.6-w*.9;if(s>bs){bs=s;best=m}}play(best)}

function undo(){if(busy)return;clearTimeout(cpuT);if(!hist.length)return;let e;do{e=hist.pop()}while($('#cpu').checked&&hist.length&&!e.st.w);
 st=e.st;last=e.last;msg=e.msg;over=e.over;sel=null;moves=[];am={f:e.m.t,t:e.m.f};render()}
// ---- weapons & death scenes ----
const WP={p:'🔪',n:'🗡️',b:'🏹',r:'🔨',q:'🔱',k:'🪓'},NAMEW={p:'dagger',n:'sword',b:'bow',r:'warhammer',q:'trident',k:'axe'};
const LAST={p:['It was only a pawn.','Tell my mother I advanced.','I never even reached the eighth rank...','Forward. Always forward. Never back.','A footsoldier’s death. Unmourned.','So this is what sacrifice feels like.','Somebody had to be first.'],
n:['The horse screams.','He never saw the fork coming.','Its hooves kick at nothing.','The knight dies leaping.','A leap into oblivion.','Even the bravest charge ends in mud.','The stallion neighs one last time.'],
b:['Absolved.','Confession is over.','The diagonal runs red.','Forgive me, for I have been sliced.','Heaven is not taking calls.','Holy ground. Unholy ending.','Amen. Amen. AMEN.'],
r:['The tower crumbles.','Stone cannot bleed. It tried.','The fortress falls.','Its walls drink blood.','Ten thousand bricks, one scream.','No castle is eternal.','Rubble. Dust. Silence.'],
q:['The queen falls. Long may she not reign.','Her crown rolls into the dark.','Hell hath no fury like a queen unmade.','She ruled the board. Now it rules her.','Even royalty bleeds red.','The most powerful piece dies like the rest.','All hail the fallen queen.']};
const stage=$('#stage'),wait=ms=>new Promise(r=>setTimeout(r,ms)),anim=(el,k,o)=>el.animate(k,{fill:'forwards',...o}).finished;
function mk(cls,html,css){const d=document.createElement('div');d.className=cls;d.innerHTML=html||'';Object.assign(d.style,css);stage.appendChild(d);return d}
LAST.k=['The king is dead. Checkmate.','Long live... no one.','The crown has no head left to wear it.','His empire ends in a red mist.','Checkmate. The throne is vacant.','Every subject watched him fall.','The king is dead. Silence in the court.'];
const BAGS={},MODES=['sig','impale','shred','explode','melt','book','punt','crush'];
function pick(key,arr){let b=BAGS[key];if(!b||!b.length){b=arr.map((_,i)=>i).sort(()=>Math.random()-.5);if(b.length>1&&b[b.length-1]===BAGS[key+'L'])b.unshift(b.pop())}const i=b.pop();BAGS[key]=b;BAGS[key+'L']=i;return arr[i]}
async function generic(md,vic,x,y,q,du,dir,T,vs,v){
 if(md=='impale'){const e=vic();bleed(x,y,30,0,-1,1.2);pulse(x,y,6,120);
  await anim(e,[{transform:'none'},{transform:T(0,-q*.9,0,1.5),offset:.25},{transform:T(q*.06,-q*.9,8,1.5),offset:.35},{transform:T(-q*.06,-q*.9,-8,1.5),offset:.45},{transform:T(q*.06,-q*.9,8,1.5),offset:.55},{transform:T(dir*q*.2,q*.5,-90*dir,.8),offset:.85},{transform:T(dir*q*.2,q*.5,-90*dir,.8),opacity:0}],{duration:du*1.8});
  bleed(x,y,50,0,0,1.5);smear(x,y);e.remove()}
 else if(md=='shred'){const n=8,a=[];for(let i=0;i<n;i++){const e=vic(`inset(0 ${(n-1-i)*100/n}% 0 ${i*100/n}%)`),dl=i*60*(du/700);
   a.push(anim(e,[{transform:'none',opacity:1},{transform:T(R(-6,6),-q*.2,R(-10,10),1.05),offset:.3},{transform:T(R(-1,1)*q,q*R(.8,2),R(-180,180),.6),opacity:0}],{duration:du*1.3,delay:dl,easing:'ease-in'}).then(()=>e.remove()));
   setTimeout(()=>bleed(x+(i/n-.5)*q,y,8,0,0,.8),dl)}await Promise.all(a);smear(x,y+q*.4)}
 else if(md=='explode'){const e=vic();pulse(x,y,3,70);
  await anim(e,[{transform:'none'},{transform:T(0,0,360,1.6),offset:.5},{transform:T(0,0,900,2.4),opacity:.9,offset:.9},{transform:T(0,0,900,2.6),opacity:0}],{duration:du*.9,easing:'ease-in'});e.remove();gore(vs,v,true);
  const a=[];for(let i=0;i<6;i++){const an=i/6*6.283,e=vic(`polygon(${R(0,40)}% ${R(0,40)}%,${R(60,100)}% ${R(0,40)}%,${R(60,100)}% ${R(60,100)}%,${R(0,40)}% ${R(60,100)}%)`);
   a.push(anim(e,[{transform:'none'},{transform:T(Math.cos(an)*q*2,Math.sin(an)*q*2-q*.5,R(-500,500),.5),opacity:0}],{duration:du,easing:'ease-out'}).then(()=>e.remove()))}await Promise.all(a)}
 else if(md=='melt'){const e=vic();pulse(x,y+q*.3,10,200);
  await anim(e,[{clipPath:'inset(0 0 0 0)',transform:'none'},{clipPath:'inset(0 0 0 0)',transform:T(R(-4,4),0,-8*dir),offset:.2},{clipPath:'inset(35% 0 0 0)',transform:T(dir*q*.05,q*.1,10*dir,1.05),offset:.6},{clipPath:'inset(100% 0 0 0)',transform:T(dir*q*.08,q*.2,16*dir,1.1)}],{duration:du*2.2,easing:'ease-in-out'});
  e.remove();smear(x,y);smear(x+dir*q*.2,y+q*.2)}
 else if(md=='book'){const a=vic('inset(0 50% 0 0)'),b=vic('inset(0 0 0 50%)');bleed(x,y,60,0,0,1.3);pulse(x,y,5,90);
  await Promise.all([anim(a,[{transform:'none'},{transform:T(-q*.15,0,-4)},{transform:T(-q*.7,q*.3,-55),offset:.7},{transform:T(-q*.9,q*.8,-95),opacity:0}],{duration:du*1.4,easing:'ease-in'}),
   anim(b,[{transform:'none'},{transform:T(q*.15,0,4)},{transform:T(q*.7,q*.3,55),offset:.7},{transform:T(q*.9,q*.8,95),opacity:0}],{duration:du*1.4,easing:'ease-in'})]);
  a.remove();b.remove();smear(x-q*.5,y+q*.7);smear(x+q*.5,y+q*.7)}
 else if(md=='punt'){const e=vic(),tx=dir*q*4;bleed(x,y,40,dir,-.5,1.3);
  setTimeout(()=>bleed(x+tx/2,y-q*2,25,0,0,.8),du*.55);
  await anim(e,[{transform:'none'},{transform:T(tx*.5,-q*2.5,540),offset:.5},{transform:T(tx,q*.5,1080),opacity:.9,offset:.92},{transform:T(tx,q*.5,1080),opacity:0}],{duration:du*1.5,easing:'ease-out'});
  e.remove();smear(Math.min(Math.max(x+tx,q*.3),q*7.7),y+q*.5)}
 else{const e=vic();setTimeout(()=>{bleed(x,y+q*.3,70,0,0,1.6);smear(x-q*.4,y+q*.3);smear(x+q*.4,y+q*.3)},du*1.3*.38);
  await anim(e,[{transform:'none'},{transform:T(0,-q*.6,0,1.15),offset:.3},{transform:'translateY(0) scale(1.9,.08)',offset:.38},{transform:'translateY(0) scale(1.9,.08)',offset:.7},{transform:'translateY(0) scale(2.3,.04)',opacity:0}],{duration:du*1.3});e.remove()}}
const OPEN=['Wait— wait!','No no no no—','Please... please...','Don’t. Don’t do this.','I have a family!','Hold on, we can talk!'],
FIN=['PLEASE!! MERCY!!','I DON’T WANT TO DIE!!','I’LL DO ANYTHING!!','NOOOOOO—!!','SPARE ME!!','HAVE MERCY!!'],
TAUNT=['No.','Mercy is for the living.','You should have stayed home.','Hold still.','This will hurt.','Beg louder.'],
BEG={p:['I’m just a pawn! I never hurt anyone!','I only wanted to be a queen...','Think of my little pawn brothers!','Take the others, not me!','I’ll step aside, I swear!'],
n:['I’ll never jump again, I swear!','Spare the horse! He’s innocent!','Take my saddle, take everything!','I can’t even move straight!','My L-shaped heart can’t take it!'],
b:['I’ll pray for you! Forever!','I’ll confess everything!','Show mercy, as the saints do!','I’ve only ever moved diagonally!','Please! I’m a man of God!'],
r:['I’ll tear down my own walls!','Let me live and I’ll guard your castle!','I’ve stood here since move one!','I’ll surrender the whole fortress!','My stones are crumbling already...'],
q:['I’ll give you my crown!','I’ll kneel! I’ll serve you!','Take my kingdom, just let me LIVE!','I was the most loyal queen!','Name your price, anything!'],
k:['I yield! I surrender the throne!','Take my crown! Take my kingdom!','I abdicate! I abdicate!','Spare your king! I command— I beg—!','My people need me!']};
const HELP=['SOMEBODY HELP ME!!','HELP!! ANYONE!! HELP!!','MOMMYYY!!','GUARDS!! GUARDS!!','HELP MEEEE!! PLEASE!!','IS ANYONE THERE?!','SAVE ME!! SOMEBODY!!'],
SOB=['*sobbing* please... please...','I’m begging you... I’m begging...','*choking sobs* no... no...','I can’t... I can’t breathe...','*whimpering* don’t... don’t...','Oh god... oh god...'],
SCREAM=['AAAAAAAAAHHHHHH!!!','NOOOOOOOOOO—!!!','HEEEEEEELP MEEEEE!!!','AAAAAAAAAAAGH!!!','PLEEEEEEASE!!! AAAAH!!!'];
function scream(){if(!$('#snd').checked)return;try{ac=ac||new AudioContext();const t=ac.currentTime,o=ac.createOscillator(),l=ac.createOscillator(),lg=ac.createGain(),g=ac.createGain(),f=ac.createBiquadFilter();o.type='sawtooth';o.frequency.setValueAtTime(520,t);o.frequency.linearRampToValueAtTime(900,t+.5);l.frequency.value=14;lg.gain.value=50;l.connect(lg).connect(o.frequency);f.type='bandpass';f.frequency.value=1400;g.gain.setValueAtTime(0,t);g.gain.linearRampToValueAtTime(.3,t+.05);g.gain.exponentialRampToValueAtTime(.001,t+.8);o.connect(f).connect(g).connect(ac.destination);o.start(t);l.start(t);o.stop(t+.8);l.stop(t+.8)}catch(e){}}
function thump(){if(!$('#snd').checked)return;try{ac=ac||new AudioContext();const t=ac.currentTime,o=ac.createOscillator(),g=ac.createGain();o.frequency.setValueAtTime(70,t);o.frequency.exponentialRampToValueAtTime(35,t+.18);g.gain.setValueAtTime(.9,t);g.gain.exponentialRampToValueAtTime(.001,t+.22);o.connect(g).connect(ac.destination);o.start(t);o.stop(t+.25)}catch(e){}}
async function say(txt,sq,cls,fs,sp){const S=wrap.clientWidth,q=S/8,x=((sq&7)+.5)*q,y=((sq>>3)+.5)*q,d=mk('beg '+(cls||''),'',{left:Math.min(Math.max(x,S*.3),S*.7)+'px',top:(sq>>3<2?y+q*.75:y-q*.8)+'px'});if(fs)d.style.fontSize=fs;
 for(let i=1;i<=txt.length;i++){d.textContent=txt.slice(0,i);await wait(sp||32)}return d}
async function plea(vs,v,from){const S=wrap.clientWidth,q=S/8,x=((vs&7)+.5)*q,y=((vs>>3)+.5)*q,k=v.toLowerCase(),wh=isW(v)?'w':'b';
 for(const p of['top','bottom'])mk('bar','',{[p]:0}).animate([{height:'0%'},{height:'11%'}],{duration:350,fill:'forwards'});
 const e=mk('vic '+wh,G[k],{left:x-q/2+'px',top:y-q/2+'px',width:q+'px',height:q+'px',fontSize:q*.78+'px'}),
 sh=sc=>e.animate([{transform:`translate(-2px,0) scale(${sc})`},{transform:`translate(2px,2px) scale(${sc+.02})`}],{duration:55,iterations:Infinity,direction:'alternate'});
 let an=sh(1.08),b;await wait(400);thump();
 const big='clamp(17px,5.2vw,30px)';
 b=await say(pick('o',OPEN),vs);await wait(300);b.remove();thump();
 b=await say(pick('b'+k,BEG[k]),vs);await wait(400);b.remove();thump();
 an.cancel();an=sh(1.15);b=await say(pick('s',SOB),vs);await wait(500);b.remove();thump();
 an.cancel();an=sh(1.25);scream();shake=Math.max(shake,16);b=await say(pick('h',HELP),vs,'',big,18);await wait(600);b.remove();
 b=await say(pick('c'+k,BEG[k]),vs);await wait(350);b.remove();thump();
 scream();shake=Math.max(shake,20);b=await say(pick('f',FIN),vs,'',big,18);await wait(500);b.remove();
 an.cancel();an=sh(1.4);scream();shake=Math.max(shake,28);b=await say(pick('z',SCREAM),vs,'',`clamp(22px,7vw,40px)`,14);await wait(900);b.remove();thump();
 if(from!=null){an.cancel();an=sh(1.1);b=await say(pick('t',TAUNT),from,'vs');await wait(800);b.remove()}
 return e}
async function death(vs,v,t){const q=wrap.clientWidth/8,x=((vs&7)+.5)*q,y=((vs>>3)+.5)*q,k=v.toLowerCase(),g=G[k],du=700*t,wh=isW(v)?'w':'b',dir=Math.random()<.5?-1:1;
 const vic=clip=>mk('vic '+wh,g,{left:x-q/2+'px',top:y-q/2+'px',width:q+'px',height:q+'px',fontSize:q*.78+'px',clipPath:clip||''}),
 T=(tx,ty,r,sc)=>`translate(${tx}px,${ty}px) rotate(${r}deg) scale(${sc||1})`;
 const md=pick('m'+k,MODES),c=mk('cpt',pick('c'+k,LAST[k]));c.animate([{opacity:0,transform:'translateY(10px)'},{opacity:1,transform:'none',offset:.2},{opacity:1,offset:.8},{opacity:0}],{duration:1200*t,fill:'forwards'});
 if(md!='sig')await generic(md,vic,x,y,q,du,dir,T,vs,v);else if(k=='p'){// decapitation: head flies, body crumples
  const h=vic('inset(0 0 56% 0)'),b=vic('inset(44% 0 0 0)'),d=du*1.8;bleed(x,y-q*.2,40,dir,0,1.2);pulse(x,y-q*.1,7,110);
  const hd=anim(h,[{transform:'none'},{transform:T(dir*q*.8,-q*1.4,200),offset:.4},{transform:T(dir*q*2.2,q*.2,520),offset:.85},{transform:T(dir*q*2.2,q*.2,520),opacity:0}],{duration:d,easing:'ease-out'});
  await anim(b,[{transform:'none'},{transform:T(0,q*.04,-6*dir,.98),offset:.25},{transform:T(-dir*q*.1,q*.2,-30*dir,.9),offset:.55},{transform:T(-dir*q*.2,q*.5,-80*dir,.8),offset:.85},{transform:T(-dir*q*.2,q*.5,-80*dir,.8),opacity:0}],{duration:d});
  await hd;smear(x+dir*q*2.2,y+q*.2);h.remove();b.remove()}
 else if(k=='n'){// legs hacked off, torso slams down
  const u=vic('inset(0 0 44% 0)'),l=vic('inset(56% 0 0 0)'),d=du*1.4;bleed(x,y+q*.05,45,0,0,1.1);pulse(x,y,6,120);
  anim(l,[{transform:'none'},{transform:T(-dir*q*1.3,q*.1,-200*dir),offset:.5},{transform:T(-dir*q*2,q*.4,-480*dir),offset:.9},{transform:T(-dir*q*2,q*.4,-480*dir),opacity:0}],{duration:d,easing:'ease-out'});
  await anim(u,[{transform:'none'},{transform:T(0,-q*.15,-22*dir,1.25),offset:.3},{transform:T(dir*q*.2,q*.1,-35*dir,1.15),offset:.55},{transform:T(dir*q*.3,q*.45,60*dir,.85),offset:.85},{transform:T(dir*q*.3,q*.45,60*dir,.85),opacity:0}],{duration:d});
  smear(x-dir*q*2,y+q*.4);u.remove();l.remove()}
 else if(k=='b'){// mitre sliced diagonally
  const a=vic('polygon(0 0,100% 0,100% 38%,0 62%)'),b=vic('polygon(0 62%,100% 38%,100% 100%,0 100%)');
  for(let i=0;i<6;i++)bleed(x+(i/5-.5)*q*.7,y+(.1-.2*i/5)*q,10,0,0,.9);pulse(x,y,5,100);
  await Promise.all([anim(a,[{transform:'none'},{transform:T(q*.3,-q*.25,14),offset:.35},{transform:T(q*1,q*.3,70),offset:.85},{transform:T(q*1,q*.3,70),opacity:0}],{duration:du*1.3}),
   anim(b,[{transform:'none'},{transform:T(-q*.1,q*.1,-6),offset:.35},{transform:T(-q*.7,q*.5,-50),offset:.85},{transform:T(-q*.7,q*.5,-50),opacity:0}],{duration:du*1.3})]);a.remove();b.remove()}
 else if(k=='r'){// tower shatters into bloody rubble
  const fr=[];for(let r=0;r<3;r++)for(let cc=0;cc<3;cc++){const e=vic(`inset(${r*33.4}% ${(2-cc)*33.4}% ${(2-r)*33.4}% ${cc*33.4}%)`),vx=(cc-1+R(-.4,.4))*q*1.6,vy=(r-1)*q*1.2,ro=R(-400,400),tr=R(-4,4);
   fr.push(anim(e,[{transform:'none'},{transform:T(tr,0,tr)},{transform:T(-tr,0,-tr),offset:.3},{transform:T(vx*.6,vy*.6-q*.7,ro*.5),offset:.6},{transform:T(vx,vy+q*.6,ro,.8),opacity:.9,offset:.9},{transform:T(vx,vy+q*.6,ro,.8),opacity:0}],{duration:du*1.6}).then(()=>e.remove()))}
  setTimeout(()=>{bleed(x,y,70,0,0,1.5);smear(x,y)},du*.4);await Promise.all(fr)}
 else if(k=='q'){// crown severed, slow bloody collapse
  const cr=vic('inset(0 0 70% 0)'),b=vic('inset(30% 0 0 0)'),d=du*1.9;
  setTimeout(()=>{bleed(x,y-q*.3,60,0,0,1.4,50);pulse(x,y-q*.2,10,130)},d*.28);
  anim(cr,[{transform:'none'},{transform:'none',offset:.28},{transform:T(dir*q*.5,-q*1.6,300),offset:.55},{transform:T(dir*q*1.4,q*.6,640),offset:.9},{transform:T(dir*q*1.4,q*.6,640),opacity:0}],{duration:d});
  await anim(b,[{transform:'none'},{transform:'scale(1.35) translateY(-8%)',offset:.28},{transform:'scale(1.35) translateY(-8%) rotate(-6deg)',offset:.4},{transform:T(0,q*.35,-20,.95),offset:.7},{transform:T(-dir*q*.1,q*.7,-95*dir,.75),offset:.92},{transform:T(-dir*q*.1,q*.7,-95*dir,.75),opacity:0}],{duration:d});
  smear(x+dir*q*1.4,y+q*.6);cr.remove();b.remove()}
 else{// king bursts apart
  const cr=vic('inset(0 0 70% 0)'),b=vic('inset(30% 0 0 0)');setTimeout(()=>bleed(x,y,90,0,0,1.8,40),du*.4);pulse(x,y,8,100);
  anim(cr,[{transform:'none'},{transform:T(0,-q*2,360),offset:.5},{transform:T(dir*q,q*.5,720),offset:.9},{transform:T(dir*q,q*.5,720),opacity:0}],{duration:du*1.6});
  await anim(b,[{transform:'none'},{transform:T(2,0,3)},{transform:T(-2,0,-3),offset:.3},{transform:'scale(1.6)',offset:.6},{transform:'scale(2.2,.1)',opacity:0}],{duration:du*1.6});smear(x,y);cr.remove();b.remove()}
 await wait(250*t)}
async function kingDeath(vs,v){const S=wrap.clientWidth,q=S/8,x=((vs&7)+.5)*q,y=((vs>>3)+.5)*q,dim=mk('dim','',{background:`radial-gradient(circle at ${x}px ${y}px,transparent ${q*.7}px,rgba(0,0,0,.8))`});
 dim.animate([{opacity:0},{opacity:1}],{duration:300,fill:'forwards'});(await plea(vs,v,null)).remove();mk('flash').animate([{opacity:.9},{opacity:0}],{duration:300});
 gore(vs,v,true);await death(vs,v,1.5);await anim(dim,[{opacity:1},{opacity:0}],{duration:250});stage.innerHTML=''}
async function scene(from,vs,v,a,old){const S=wrap.clientWidth,q=S/8,cx=s=>((s&7)+.5)*q,cy=s=>((s>>3)+.5)*q,t=v.toLowerCase()=='q'?1.7:1,
 x0=cx(from),y0=cy(from),x1=cx(vs),y1=cy(vs),dx=x1-x0,dy=y1-y0,dist=Math.hypot(dx,dy),ang=Math.atan2(dy,dx),fs=q*.62;
 const dim=mk('dim','',{background:`radial-gradient(circle at ${x1}px ${y1}px,transparent ${q*.7}px,rgba(0,0,0,.78))`});dim.animate([{opacity:0},{opacity:1}],{duration:220,fill:'forwards'});
 const h0={...old,b:old.b.slice()};h0.b[vs]='';vw=h0;render();const pe=await plea(vs,v,from);
 const w=mk('wpn',WP[a.toLowerCase()],{left:x0-fs/2+'px',top:y0-fs/2+'px',fontSize:fs+'px'}),bx=-Math.cos(ang)*q*.45,by=-Math.sin(ang)*q*.45;
 await anim(w,[{transform:'scale(.3)',opacity:0},{transform:`translate(${bx}px,${by}px) scale(1.2) rotate(-70deg)`,opacity:1}],{duration:300,easing:'ease-out'});
 await wait(120);
 const sl=mk('slash','',{left:x0+'px',top:y0+'px',width:dist+'px'}),rt=`rotate(${ang}rad)`;
 sl.animate([{transform:rt+' scaleX(0)',opacity:1},{transform:rt+' scaleX(1)',opacity:1,offset:.5},{transform:rt+' scaleX(1)',opacity:0}],{duration:260,fill:'forwards'});
 await anim(w,[{transform:`translate(${bx}px,${by}px) scale(1.2) rotate(-70deg)`},{transform:`translate(${dx}px,${dy}px) scale(1.5) rotate(160deg)`}],{duration:140,easing:'cubic-bezier(.6,0,1,.6)'});
 const fl=mk('flash');fl.animate([{opacity:.9},{opacity:0}],{duration:200});pe.remove();
 const h={...old,b:old.b.slice()};h.b[vs]='';vw=h;render();
 gore(vs,v,false);shake=Math.max(shake,{r:26,k:22,q:18}[a.toLowerCase()]||0);
 anim(w,[{opacity:1},{opacity:0}],{duration:500,delay:300});
 await wait(90*t);await death(vs,v,t);
 await anim(dim,[{opacity:1},{opacity:0}],{duration:250});stage.innerHTML=''}
// ---- gore ----
let P=[],stains=[],shake=0,dirty=1,bw=0,fw=0,tn=0;
const R=(a,b)=>a+Math.random()*(b-a),FR=[[200,14,20],[130,0,6]],OLD=[72,8,10];
function splat(x,y,r,a){if(x<0||x>1||y<0||y>1)return;stains.push({k:0,t:tn,x,y,r,a:a||R(.4,.85),sx:R(.6,1),rot:R(0,3.14),f:Math.random()<.35?FR[0]:FR[1],lb:Array.from({length:9},()=>R(.7,1.3))});if(stains.length>1200)stains.shift();dirty=1}
function streak(x,y,ang,len,w){stains.push({k:2,t:tn,x,y,ang,len,w,f:Math.random()<.35?FR[0]:FR[1]});dirty=1}
function smear(px,py){const S=wrap.clientWidth;for(let i=0;i<16;i++)splat(px/S+R(-.05,.05),py/S+R(-.05,.05),R(.008,.03),R(.5,.9));splat(px/S,py/S,.05,.9);sfx(0)}
function bleed(x,y,n,dx,dy,sp,h){const S=wrap.clientWidth,u=S/560;sp=sp||1;for(let i=0;i<n;i++){const an=R(0,6.283),s=R(20,260)*u*sp;P.push({t:0,x,y,vx:Math.cos(an)*s+dx*R(60,300)*u*sp,vy:Math.sin(an)*s*.8+dy*R(60,300)*u*sp,z:(h||30)*u,vz:R(160,520)*u*sp,r:R(1.2,3.6)*u,c:Math.random()<.3?'#e01a1a':'#8a0000'})}shake=Math.max(shake,5)}
async function pulse(x,y,n,gap){for(let i=0;i<n;i++){bleed(x,y,12,0,0,1.1,40);await wait(gap)}}
function gore(sq,p,big){const S=wrap.clientWidth,u=S/560,x=((sq&7)+.5)*S/8,y=((sq>>3)+.5)*S/8,wh=isW(p);
 for(let i=0;i<(big?260:110);i++){const an=R(0,6.283),sp=(40+Math.random()*Math.random()*640)*u;
  P.push({t:0,x,y,vx:Math.cos(an)*sp,vy:Math.sin(an)*sp*.8,z:10*u,vz:R(120,560)*u,r:R(1.2,4)*u*(big?1.3:1),c:Math.random()<.25?'#e01a1a':'#8a0000'})}
 for(let i=0;i<(big?15:9);i++){const an=R(0,6.283),sp=R(80,420)*u,k=big?1.5:1,pts=[];
  for(let j=0;j<5;j++)pts.push([Math.cos(j*1.257+R(0,.5)),Math.sin(j*1.257+R(0,.5))].map(v=>v*R(4,10)*u*k));
  P.push({t:1,x,y,vx:Math.cos(an)*sp,vy:Math.sin(an)*sp*.8,z:10*u,vz:R(200,520)*u,rot:0,vr:R(-12,12),pts,c:Math.random()<.5?'#9a1212':wh?'#ece6d8':'#262626'})}
 P.push({t:2,x,y,r:0,max:S/(big?2:3.2),life:1});
 for(let i=0;i<(big?5:3);i++)P.push({t:3,x:x+R(-10,10)*u,y:y+R(-10,10)*u,vx:R(-30,30)*u,vy:R(-30,30)*u,r:R(18,34)*u,life:1});
 shake=big?24:12;
 for(let i=0;i<(big?34:16);i++)splat(x/S+R(-.12,.12),y/S+R(-.12,.12),R(.008,.04),R(.4,.85));
 for(let i=0;i<(big?30:16);i++){const a=R(0,6.283);streak(x/S+Math.cos(a)*.03,y/S+Math.sin(a)*.03,a,R(.05,big?.26:.18),R(.003,.009))}
 splat(x/S,y/S,big?.1:.06,.9);sfx(big)}
function tick(dt){const S=wrap.clientWidth,u=S/560,g=1500*u;
 for(const q of P){if(q.t==2){q.life-=dt*2.2;q.r=q.max*(1-q.life*q.life);continue}
  if(q.t==3){q.life-=dt*.8;q.r+=dt*50*u;q.x+=q.vx*dt;q.y+=q.vy*dt;continue}
  q.vz-=g*dt;q.x+=q.vx*dt;q.y+=q.vy*dt;q.z+=q.vz*dt;if(q.t==1)q.rot+=q.vr*dt;
  if(q.z<=0){q.z=0;
   if(q.t==0){q.dead=1;if(Math.random()<.6)splat(q.x/S,q.y/S,q.r*R(1,2.2)/S)}
   else if(q.vz<-90*u){q.vz*=-.35;q.vx*=.6;q.vy*=.6;q.vr*=.5;splat(q.x/S,q.y/S,R(.006,.02),.6)}
   else{q.vz=0;q.vx*=.85;q.vy*=.85;q.vr*=.8;if(Math.hypot(q.vx,q.vy)<25*u){q.dead=1;stains.push({k:1,t:tn,x:q.x/S,y:q.y/S,rot:q.rot,pts:q.pts.map(p=>[p[0]/S,p[1]/S]),c:q.c});dirty=1}}}}
 P=P.filter(q=>!q.dead&&!((q.t==2||q.t==3)&&q.life<=0));
 shake*=.86;wrap.style.transform=shake>.3?`translate(${R(-.5,.5)*shake}px,${R(-.5,.5)*shake}px)`:''}
function poly(x,pts,fill,stroke){x.beginPath();pts.forEach((p,i)=>i?x.lineTo(p[0],p[1]):x.moveTo(p[0],p[1]));x.closePath();x.fillStyle=fill;x.fill();x.strokeStyle=stroke;x.lineWidth=1.5;x.stroke()}
function mix(a,b,f){return a.map((v,i)=>Math.round(v+(b[i]-v)*f))}
function smooth(x,pts){const n=pts.length,m=(a,b)=>[(a[0]+b[0])/2,(a[1]+b[1])/2],s=m(pts[0],pts[1]);x.beginPath();x.moveTo(s[0],s[1]);for(let i=1;i<=n;i++){const p=pts[i%n],e=m(p,pts[(i+1)%n]);x.quadraticCurveTo(p[0],p[1],e[0],e[1])}x.closePath()}
function drawBG(){const S=wrap.clientWidth,d=devicePixelRatio||1,w=Math.round(S*d);if(bw!=w){bg.width=bg.height=w;bw=w}
 const x=bg.getContext('2d'),cs=getComputedStyle(document.documentElement),lt=cs.getPropertyValue('--lt'),dk=cs.getPropertyValue('--dk'),q=S/8;
 x.setTransform(d,0,0,d,0,0);
 for(let r=0;r<8;r++)for(let c=0;c<8;c++){x.fillStyle=(r+c)&1?dk:lt;x.fillRect(c*q,r*q,q,q)}
 for(const s of stains){const f=Math.min(1,Math.max(0,(tn-s.t-2)/6)),al=(s.a||1)*(1-.45*f);// fresh for 2 turns, then dries darker and ~55% see-through
  x.save();x.translate(s.x*S,s.y*S);
  if(s.k==1){x.rotate(s.rot);x.globalAlpha=.55*(1-.4*f);x.fillStyle='#600';x.beginPath();x.ellipse(0,0,S*.03,S*.018,0,0,6.283);x.fill();x.globalAlpha=1-.4*f;poly(x,s.pts.map(p=>[p[0]*S,p[1]*S]),s.c,'#4a0000')}
  else if(s.k==2){const c=mix(s.f,OLD,f*.8),L=s.len*S,w=s.w*S;x.rotate(s.ang);x.fillStyle=`rgba(${c},${al})`;x.beginPath();x.moveTo(0,-w);x.quadraticCurveTo(L*.55,-w*.35,L,0);x.quadraticCurveTo(L*.55,w*.35,0,w);x.closePath();x.fill();x.beginPath();x.arc(L+w*1.4,0,w*.9,0,6.283);x.fill()}
  else{const c=mix(s.f,OLD,f*.8),r=s.r*S,pts=s.lb.map((l,i)=>[Math.cos(i/9*6.283)*r*l,Math.sin(i/9*6.283)*r*l]);x.rotate(s.rot);x.scale(1,s.sx);
   smooth(x,pts);x.fillStyle=`rgba(${c},${al})`;x.fill();
   if(r>S*.012){smooth(x,pts.map(p=>[p[0]*.55,p[1]*.55]));x.fillStyle=`rgba(${mix(c,[30,0,0],.5)},${al*.55})`;x.fill();
    x.fillStyle=`rgba(255,200,200,${.3*(1-f)*al})`;x.beginPath();x.ellipse(-r*.3,-r*.3,r*.22,r*.12,-.6,0,6.283);x.fill()}}
  x.restore()}
 x.globalAlpha=1;dirty=0}
function drawFX(){const S=wrap.clientWidth,d=devicePixelRatio||1,W=S*1.4,w=Math.round(W*d),u=S/560;if(fw!=w){fx.width=fx.height=w;fw=w}
 const x=fx.getContext('2d');x.setTransform(d,0,0,d,0,0);x.clearRect(0,0,W,W);x.translate(S*.2,S*.2);
 for(const q of P){if(q.t==2){x.beginPath();x.arc(q.x,q.y,q.r,0,6.283);x.fillStyle=`rgba(255,120,90,${q.life*.25})`;x.fill();x.strokeStyle=`rgba(255,230,210,${q.life})`;x.lineWidth=6*q.life*u;x.stroke();continue}
  if(q.t==3){const gr=x.createRadialGradient(q.x,q.y,0,q.x,q.y,q.r);gr.addColorStop(0,`rgba(150,0,0,${.35*q.life})`);gr.addColorStop(1,'rgba(150,0,0,0)');x.fillStyle=gr;x.fillRect(q.x-q.r,q.y-q.r,q.r*2,q.r*2);continue}
  if(q.z>2){x.fillStyle='rgba(0,0,0,.22)';x.beginPath();x.ellipse(q.x,q.y,(q.r||6*u),(q.r||6*u)*.6,0,0,6.283);x.fill()}
  x.save();x.translate(q.x,q.y-q.z);
  if(q.t==0){x.rotate(Math.atan2(q.vy-q.vz*.5,q.vx));const sp=Math.min(3,Math.hypot(q.vx,q.vy-q.vz)/300);x.fillStyle=q.c;x.beginPath();x.ellipse(0,0,q.r*(1+sp),q.r*.85,0,0,6.283);x.fill();x.fillStyle='rgba(255,180,180,.45)';x.beginPath();x.arc(q.r*.3,-q.r*.25,q.r*.28,0,6.283);x.fill()}
  else{x.rotate(q.rot);poly(x,q.pts,q.c,'#4a0000')}
  x.restore()}}
let ac,lastT=performance.now();
function sfx(big){if(!$('#snd').checked)return;try{ac=ac||new AudioContext();const t=ac.currentTime,n=ac.sampleRate*.35|0,buf=ac.createBuffer(1,n,ac.sampleRate),d=buf.getChannelData(0);
 for(let i=0;i<n;i++)d[i]=(Math.random()*2-1)*Math.pow(1-i/n,3);
 const s=ac.createBufferSource(),f=ac.createBiquadFilter(),g=ac.createGain();s.buffer=buf;f.type='lowpass';f.frequency.value=900;g.gain.value=big?1:.7;s.connect(f).connect(g).connect(ac.destination);s.start(t);
 const o=ac.createOscillator(),og=ac.createGain();o.frequency.setValueAtTime(140,t);o.frequency.exponentialRampToValueAtTime(30,t+.25);og.gain.setValueAtTime(.8,t);og.gain.exponentialRampToValueAtTime(.001,t+.3);o.connect(og).connect(ac.destination);o.start(t);o.stop(t+.3)}catch(e){}}
function loop(now){const dt=Math.min(.033,(now-lastT)/1000);lastT=now;tick(dt);if(dirty)drawBG();drawFX();requestAnimationFrame(loop)}
addEventListener('resize',()=>dirty=1);
$('#nb').onclick=reset;$('#ub').onclick=undo;addEventListener('keydown',e=>{if((e.ctrlKey||e.metaKey)&&e.key=='z'){e.preventDefault();undo()}});$('#cpu').onchange=()=>{if(!over&&$('#cpu').checked&&!st.w)cpuMove()};
reset();requestAnimationFrame(loop);
