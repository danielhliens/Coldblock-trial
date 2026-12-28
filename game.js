/* Turf War rules and rival. No drawing in here: the same file runs in the page and in the test bots.
   A game is plain data (JSON), so it can be copied for undo, looked ahead on by the rival, and saved. */
(function(root){
'use strict';
const TURNS=15, PLAYS=2, MOVES=2, OFFER=4, HOOD_MAX=4, OUT=2, TURF=.75, LEVEL=.6, GROUND_BONUS=.25, DIG=.2, DIG_MAX=1, REACH=4, COUNTER=.1, WAR_HOOD=.02, WAR_LEVEL=.02, BLD_BONUS=.1, HAND_MAX=7;
const HQ={hp:700,at:40};
// ground: 0 park, 1 packed streets, 2 open streets, 3 water, 4 main road
const GROUND=['Park','Packed streets','Open streets','By water','Main road'];
// path: which distance table it travels by (D streets, O cuts across, W slow on side streets)
const UNITS=[
 {n:'Runner',  hp:110,at:19,sp:70,mv:3,likes:4,path:'D',does:'Slows the first enemy it meets'},
 {n:'Off-road',hp:170,at:31,sp:60,mv:2,likes:0,path:'O',does:'Cuts across parks and blocks, hits the back'},
 {n:'Guard',   hp:380,at:29,sp:25,mv:1,likes:3,path:'D',does:'Soaks up damage at the front'},
 {n:'Heavy',   hp:320,at:34,sp:20,mv:1,likes:2,path:'W',does:'Hits up to three at once'},
 {n:'Swarm',   hp:175,at:29,sp:45,mv:2,likes:1,path:'D',does:'Strong attack on one target'},
 {n:'Support', hp:140,at:12,sp:45,mv:2,likes:1,path:'D',does:'Allies in the fight get +15% Attack'}];
const BLDS=[{n:'Attack building',s:'Attack'},{n:'HP building',s:'HP'},{n:'Speed building',s:'Speed'}];
const ENHS=[{n:'DIG IN',d:'Doubles a fighter’s dug-in bonus'},{n:'Speed +40%',d:'One fighter, for good'},{n:'Attack +25%',d:'One fighter, for good'},{n:'HP +25%',d:'One fighter, for good'}];
// cards: 0-5 fighters, 6-8 buildings, 9-12 enhancements
const isUnit=c=>c<6,isBld=c=>c>5&&c<9,isEnh=c=>c>8;

let M;                                                        // the board in play
function setBoard(b){
  const P=b.posts.length,full=t=>{const m=new Float32Array(P*P);let q=0;for(let i=0;i<P;i++)for(let j=0;j<i;j++)m[i*P+j]=m[j*P+i]=t[q++]/100;return m};
  const H=b.hoods.length,adj=b.adj.map(r=>new Set(r)),hop=adj.map((_,s)=>{const d=Array(H).fill(99),q=[s];d[s]=0;while(q.length){const a=q.shift();for(const c of adj[a])if(d[c]>90){d[c]=d[a]+1;q.push(c)}}return d});
  M={H,P,adj,hop,hood:b.posts.map(p=>p[0]),ground:b.posts.map(p=>p[1]),xy:b.posts.map(p=>[p[2],p[3]]),posts:b.hoods.map((_,h)=>b.posts.flatMap((p,i)=>p[0]===h?[i]:[])),D:full(b.D),O:full(b.O),W:full(b.W),need:Math.ceil(TURF*H-1e-9)};
  M.near=M.xy.map(a=>M.xy.flatMap((c,i)=>Math.hypot(a[0]-c[0],a[1]-c[1])<HQ_ROOM*(b.k||1)?[i]:[]));return M;
}
// ---- luck: a small seeded generator kept inside the game
const rnd=g=>{let t=g.seed=(g.seed+0x6D2B79F5)|0;t=Math.imul(t^t>>>15,1|t);t^=t+Math.imul(t^t>>>7,61|t);return((t^t>>>14)>>>0)/4294967296};
const ri=(g,n)=>Math.floor(rnd(g)*n),pick=(g,a)=>a[ri(g,a.length)];
const clone=g=>({...g,ow:g.ow.slice(),s:g.s.map(s=>({...s,u:s.u.map(u=>({...u,m:u.m.slice()})),b:s.b.map(b=>({...b})),hand:s.hand.slice()}))});

// ---- reading the board
const hoods=(g,k)=>{let c=0;for(const o of g.ow)c+=o===k;return c};
const levels=(g,k)=>g.s[k].u.reduce((a,u)=>a+u.l-1,0)+g.s[k].b.reduce((a,b)=>a+b.l-1,0);
const atHQ=(g,k,u)=>u.p===g.s[k].hq;
const inHood=(g,k,h)=>g.s[k].u.filter(u=>!u.o&&M.hood[u.p]===h);
const crowd=(g,k,h)=>g.s[k].u.reduce((n,u)=>n+(!u.o&&M.hood[u.p]===h&&!atHQ(g,k,u)),0);
const HQ_ROOM=60;                                             // spots this close to an HQ are under it (map pixels)
const taken=g=>{const t=new Set();for(const s of g.s)for(const p of M.near[s.hq])t.add(p);for(const s of g.s){for(const u of s.u)t.add(u.p);for(const b of s.b)t.add(b.p)}return t};
function stat(g,k,u,digs){
  let a=0,h=0,s=0;const ho=M.hood[u.p],U=UNITS[u.t];
  for(const b of g.s[k].b){const bh=M.hood[b.p];if(g.ow[bh]!==k)continue;if(bh===ho||M.adj[bh].has(ho)){const v=BLD_BONUS*b.l;if(b.t===0)a+=v;else if(b.t===1)h+=v;else s+=v}}
  const t=M.ground[u.p]===U.likes?GROUND_BONUS:0,L=1+LEVEL*(u.l-1),v=.05*u.v,d=digs?dug(u):0;
  return{hp:U.hp*L*(1+h+t+v+d+.25*u.m[3]),at:U.at*L*(1+a+t+v+d+.25*u.m[2]),sp:U.sp*(1+s+.4*u.m[1])};
}
const dug=u=>Math.min(DIG_MAX,DIG*u.st)*(1+u.m[0]);
const far=(u,p)=>M[UNITS[u.t].path][u.p*M.P+p];
const reaches=(g,k,u,p)=>!u.o&&far(u,p)<=stat(g,k,u).sp/100*REACH;

// ---- a fight: no luck in it
function fight(A,D,rec){
  const by=(x,y)=>x.t-y.t;A.sort(by);D.sort(by);const dt=.5,side=[A,D];
  for(let T=0;T<150;T+=dt){
    let aa=0,da=0,ap=0,dp=0;for(const x of A)if(x.h>0){aa=1;if(x.t<=T)ap=1}for(const x of D)if(x.h>0){da=1;if(x.t<=T)dp=1}
    if(!aa||!da){if(rec)rec.len=T;return aa}
    if(!ap||!dp)continue;
    const hit=[new Float64Array(D.length),new Float64Array(A.length)];
    for(let k=0;k<2;k++){const X=side[k],Y=side[1-k],H=hit[k];let sup=0,fr=-1,la=-1,pin=false,first=true;
      for(const x of X)if(x.h>0&&x.t<=T&&x.ty===5)sup+=.15;
      Y.forEach((y,i)=>{if(y.h>0&&y.t<=T){if(fr<0)fr=i;la=i;if(y.ty===0)pin=true}});if(fr<0)continue;
      for(const x of X)if(x.h>0&&x.t<=T){let a=x.a*dt*(1+sup);if(pin&&first)a*=.7;first=false;const q=x.ty===1?la:fr;H[q]+=a;
        if(x.ty===3){let c=0;for(let i=0;i<Y.length&&c<2;i++)if(i!==q&&Y[i].h>0&&Y[i].t<=T){H[i]+=a*.4;c++}}}}
    D.forEach((d,i)=>d.h-=hit[0][i]);A.forEach((d,i)=>d.h-=hit[1][i]);
  }
  if(rec)rec.len=150;return 0;
}
const entry=(g,k,u,p,m,war)=>{const s=stat(g,k,u,!war&&M.hood[u.p]===M.hood[p]&&g.ow[M.hood[p]]===k);return{h:s.hp*m,a:s.at*m,t:far(u,p)/(s.sp/100),ty:u.t,id:u.id}};
// who would join a battle at spot p that side k starts
function sides(g,k,p,hq){
  const A=g.s[k].u.filter(u=>reaches(g,k,u,p)),D=g.s[1-k].u.filter(u=>reaches(g,1-k,u,p));
  const a=A.map(u=>entry(g,k,u,p,1)),d=D.map(u=>entry(g,1-k,u,p,1));if(hq)d.push({h:HQ.hp,a:HQ.at,t:0,ty:6,id:-1});
  return{A,D,a,d};
}
const power=X=>X.reduce((s,x)=>s+Math.sqrt(x.h*x.a)/(1+x.t*.06),0);
function battle(g,k,p,hq){
  const S=sides(g,k,p,hq),sum=X=>({hp:Math.round(X.reduce((s,x)=>s+x.h,0)),at:Math.round(X.reduce((s,x)=>s+x.a,0))}),r={A:S.A,D:S.D,win:0,len:0,empty:!S.d.length};
  if(!S.a.length)return r;if(r.empty){r.win=1;return r}
  S.a.forEach(x=>x.h*=1-COUNTER);r.sa=sum(S.a);r.sd=sum(S.d);r.win=fight(S.a,S.d,r);return r;
}
// the rival's own judgement of a fight, which can be wrong
function guess(g,k,p,hq,noise){
  const S=sides(g,k,p,hq);if(!S.a.length)return{win:0,D:S.D,A:S.A};if(!S.d.length)return{win:1,D:S.D,A:S.A};
  const pa=power(S.a),pd=power(S.d);let z=Math.imul(p,2654435761)^Math.imul(g.rd,40503)^Math.imul(k+1,7919)^g.salt;z^=z>>>13;z=Math.imul(z,1274126177);z^=z>>>16;
  const n=((z&1023)+((z>>>10)&1023))/1023-1;return{win:+(pa*pa*(1-COUNTER)*(1+.5*noise*n)>pd*pd*1.05),D:S.D,A:S.A};
}
// everything side k could attack now: enemy fighters, undefended hoods, the HQ
function targets(g,k){
  const e=1-k,occ=new Set(),out=[],mine=g.s[k].u.filter(u=>!u.o),hh=M.hood[g.s[e].hq],seen=new Set();
  for(const u of g.s[e].u)if(!u.o){occ.add(M.hood[u.p]);if(atHQ(g,e,u)||seen.has(u.p))continue;seen.add(u.p);out.push({p:u.p,hq:0,h:M.hood[u.p]})}
  for(let h=0;h<M.H;h++)if(g.ow[h]===e&&!occ.has(h)&&h!==hh){let b=-1,bd=1e9;for(const p of M.posts[h])for(const u of mine){const d=far(u,p);if(d<bd){bd=d;b=p}}if(b>=0)out.push({p:b,hq:0,h,open:1})}
  out.push({p:g.s[e].hq,hq:1,h:hh});
  return out.filter(t=>mine.some(u=>reaches(g,k,u,t.p)));
}
function meeting(g){                                           // where the final War is fought
  let bp=-1,bd=1e9;for(const a of g.s[0].u)if(!a.o)for(const b of g.s[1].u)if(!b.o){const d=M.D[a.p*M.P+b.p];if(d<bd){bd=d;let best=1e9;for(let p=0;p<M.P;p++){const q=Math.max(M.D[a.p*M.P+p]/UNITS[a.t].sp,M.D[b.p*M.P+p]/UNITS[b.t].sp);if(q<best){best=q;bp=p}}}}
  return bp<0?g.s[0].hq:bp;
}
function war(g,rec){
  const p=meeting(g),X=[0,1].map(k=>{const m=1+WAR_HOOD*hoods(g,k)+WAR_LEVEL*levels(g,k);return g.s[k].u.filter(u=>!u.o).map(u=>entry(g,k,u,p,m,true))});
  if(rec){rec.p=p;rec.n=X.map(x=>x.length);rec.sum=X.map(x=>({hp:Math.round(x.reduce((s,q)=>s+q.h,0)),at:Math.round(x.reduce((s,q)=>s+q.a,0))}))}
  if(!X[0].length||!X[1].length)return X[0].length?0:X[1].length?1:hoods(g,0)>=hoods(g,1)?0:1;
  return fight(X[0],X[1],rec)?0:1;
}
function over(g){for(let k=0;k<2;k++){if(g.s[1-k].lost)return{w:k,how:'hq'};if(hoods(g,k)>=M.need)return{w:k,how:'turf'}}return null}

// ---- what a side may do
const freePosts=(g,h,t=taken(g))=>M.posts[h].filter(p=>!t.has(p));
const claimable=(g,k,h)=>g.ow[h]<0&&[...M.adj[h]].some(j=>g.ow[j]===k);
function cardSpots(g,k,c){                                     // {posts:[…], on:[unit or building ids]}
  const s=g.s[k],t=taken(g),r={posts:[],on:[]};
  if(isEnh(c)){r.on=s.u.filter(u=>u.m[c-9]<3).map(u=>u.id);return r}
  for(let h=0;h<M.H;h++)if(isUnit(c)?(g.ow[h]===k&&crowd(g,k,h)<HOOD_MAX)||claimable(g,k,h):g.ow[h]===k)r.posts.push(...freePosts(g,h,t));
  r.on=(isUnit(c)?s.u.filter(u=>u.t===c):s.b.filter(b=>b.t===c-6&&g.ow[M.hood[b.p]]===k)).map(x=>x.id);return r;
}
function moveHoods(g,k,u){                                     // hoods a fighter can move to: through its own turf only
  if(u.o)return[];const h0=M.hood[u.p],d=new Map([[h0,0]]),q=[h0];
  while(q.length){const a=q.shift();if(d.get(a)<UNITS[u.t].mv)for(const b of M.adj[a])if(!d.has(b)&&g.ow[b]===k){d.set(b,d.get(a)+1);q.push(b)}}
  return[...d.keys()].filter(h=>(h===h0&&!atHQ(g,k,u))||crowd(g,k,h)<HOOD_MAX);
}
const moveSpots=(g,k,u)=>{const t=taken(g);return moveHoods(g,k,u).flatMap(h=>freePosts(g,h,t))};
const by=(g,k,id)=>g.s[k].u.find(u=>u.id===id)||g.s[k].b.find(b=>b.id===id);

// ---- doing it. a: {t:'play',i,p} new piece · {t:'up',i,id} level or enhance · {t:'move',id,p} · {t:'attack',p,hq} · {t:'pass'}
function apply(g,k,a,judge){
  const s=g.s[k];let r=null;
  if(a.t==='play'){const c=s.hand.splice(a.i,1)[0];if(isUnit(c)){s.u.push(unit(g,c,a.p));g.ow[M.hood[a.p]]=k}else s.b.push({id:g.nid++,t:c-6,l:1,p:a.p})}
  else if(a.t==='up'){const c=s.hand.splice(a.i,1)[0],x=by(g,k,a.id);if(isEnh(c))x.m[c-9]++;else x.l++}
  else if(a.t==='move'){const u=by(g,k,a.id);u.p=a.p;u.st=0}
  else if(a.t==='attack')r=resolve(g,k,a,judge);
  return r;
}
const unit=(g,t,p)=>({id:g.nid++,t,l:1,v:0,p,o:0,st:0,m:[0,0,0,0]});
function resolve(g,k,a,judge){
  const e=1-k,h=M.hood[a.p],r=judge||battle(g,k,a.p,a.hq),out=(q,L)=>{for(const u of L){u.p=g.s[q].hq;u.o=OUT;u.st=0}};
  if(r.win){out(e,r.D);for(const u of r.A)u.v++;
    if(a.hq){g.s[e].lost=1;return r}
    if(h!==M.hood[g.s[e].hq]&&!inHood(g,e,h).length){g.ow[h]=k;r.took=h;let b=null,bd=1e9;for(const u of r.A){const d=far(u,a.p);if(d<bd){bd=d;b=u}}
      if(b&&M.hood[b.p]!==h){const t=taken(g),p=t.has(a.p)?freePosts(g,h,t)[0]:a.p;if(p!==undefined){b.p=p;b.st=0;r.moved=b.id}}}
  }else{out(k,r.A);for(const u of r.D)u.v++}
  return r;
}
// ---- cards on offer
const fighterCard=g=>ri(g,6),anyCard=g=>{const q=ri(g,100);return q<50?fighterCard(g):q<70?6+ri(g,3):9+ri(g,4)};
const offer=g=>[fighterCard(g),...Array.from({length:OFFER-1},()=>anyCard(g))];
const take=(g,k,c)=>{const h=g.s[k].hand;h.push(c);while(h.length>HAND_MAX)h.shift()};
function rest(g){for(const s of g.s)for(const u of s.u)if(u.o)u.o--;else u.st++}
function loot(g,w){g.looted=1;const L=g.s[1-w].u;if(!L.length)return null;const c=pick(g,L).t;take(g,w,c);return c}

function start(seed){
  const g={v:1,seed:seed|0,salt:0,nid:1,rd:1,ow:Array(M.H).fill(-1),s:[],looted:0,won:null};g.salt=Math.floor(rnd(g)*2**31);
  // starts: hoods with room for an HQ and at least three pieces, as far apart by road as this district allows
  const seat=h=>Math.max(...M.posts[h].map(p=>M.posts[h].filter(q=>!M.near[p].includes(q)).length)),mid=h=>M.posts[h][0];
  let pairs=[];for(let a=0;a<M.H;a++)for(let b=0;b<a;b++)if(seat(a)>2&&seat(b)>2&&M.hop[a][b]<90)pairs.push([M.D[mid(a)*M.P+mid(b)]+M.hop[a][b]*.5,a,b]);
  pairs.sort((x,y)=>y[0]-x[0]);pairs=pairs.filter((x,i)=>i<4||x[0]>pairs[0][0]*.72);let[,a,b]=pick(g,pairs);if(rnd(g)<.5)[a,b]=[b,a];
  for(const h of [a,b]){const k=g.s.length;g.ow[h]=k;
    // the HQ takes the spot with the most room around it
    const room=p=>M.near[p].filter(q=>M.hood[q]===h).length+rnd(g)*.5,hq=M.posts[h].map(p=>[room(p),p]).sort((a,b)=>a[0]-b[0])[0][1];g.s.push({u:[],b:[],hand:[],hq,lost:0});
    for(let i=0;i<3;i++)g.s[k].u.push(unit(g,fighterCard(g),pick(g,freePosts(g,h,new Set([...M.near[hq],...g.s[k].u.map(u=>u.p)])))));
    g.s[k].hand=[fighterCard(g),anyCard(g)]}
  return g;
}

// ---- the rival: tries ideas, looks at the board each would leave, keeps the best. Same rules, no peeking at the hand.
const TIER={ideas:30,noise:.5};
const strength=(g,k)=>g.s[k].u.reduce((s,u)=>{const q=stat(g,k,u,true);return s+Math.sqrt(q.hp*q.at)*(u.o?.6:1)},0);
function value(g,k,T){
  const w=over(g);if(w)return w.w===k?1e4:-1e4;const e=1-k;let v=3*(hoods(g,k)-hoods(g,e))+.045*(strength(g,k)-strength(g,e)),worst=0,best=0;
  for(const t of targets(g,e)){const r=guess(g,e,t.p,t.hq,T.noise);if(r.win){let l=t.hq?80:3;for(const u of r.D){const q=stat(g,k,u,true);l+=.02*Math.sqrt(q.hp*q.at)}worst=Math.max(worst,l)}}
  for(const t of targets(g,k)){if(guess(g,k,t.p,t.hq,T.noise).win)best=Math.max(best,t.hq?20:3)}
  v+=.35*best-worst;const left=TURNS-g.rd;if(left<=4)v+=(war(g)===k?1:-1)*(left<=1?60:8);
  let md=1e9;for(const a of g.s[k].u)if(!a.o)for(const b of g.s[e].u)md=Math.min(md,M.D[a.p*M.P+b.p]);if(md<50)v-=.3*md;return v;
}
function idea(g,k,canPlay,canMove){
  const s=g.s[k];
  if(rnd(g)<.6&&canPlay&&s.hand.length){const i=ri(g,s.hand.length),c=s.hand[i];
    if(isEnh(c))return s.u.length?{t:'up',i,id:pick(g,s.u).id}:null;
    const S=cardSpots(g,k,c);if(S.on.length&&rnd(g)<(isUnit(c)?.33:.5))return{t:'up',i,id:pick(g,S.on)};
    const hs=[...new Set(S.posts.map(p=>M.hood[p]))].flatMap(h=>g.ow[h]<0?[h,h]:[h]);if(!hs.length)return null;const h=pick(g,hs);return{t:'play',i,p:pick(g,S.posts.filter(p=>M.hood[p]===h))}}
  if(canMove&&s.u.length){const u=pick(g,s.u);if(u.o)return null;const t=taken(g),hs=moveHoods(g,k,u).filter(h=>freePosts(g,h,t).length);if(!hs.length)return null;return{t:'move',id:u.id,p:pick(g,freePosts(g,pick(g,hs),t))}}
  return null;
}
function think(g,k,canPlay,canMove,T=TIER){                    // the rival's next step, or a pass
  let best={t:'pass'},bv=value(g,k,T)-.5;
  if(canMove)for(const t of targets(g,k)){const c=clone(g),a={t:'attack',p:t.p,hq:t.hq};apply(c,k,a,guess(c,k,t.p,t.hq,T.noise));const v=value(c,k,T);if(v>bv){bv=v;best=a}}
  for(let q=0;q<T.ideas;q++){const a=idea(g,k,canPlay,canMove);if(!a)continue;const c=clone(g);apply(c,k,a);const v=value(c,k,T)+rnd(g)*.2;if(v>bv){bv=v;best=a}}
  return best;
}
function choose(g,k,cards,T=TIER){                             // which free card it takes
  let bi=0,bv=-1e9;cards.forEach((c,i)=>{let v=-1e9;for(let q=0;q<10;q++){const w=clone(g);w.seed=g.seed+q*977+i*31;w.s[k].hand=[c];const a=idea(w,k,true,false);if(!a)continue;apply(w,k,a);v=Math.max(v,value(w,k,T))}if(v>bv){bv=v;bi=i}});return bi;
}
// a side takes its free cards for the turn: the best one, then the best of the rest
function draft(g,k,cards,n=PLAYS,T=TIER){const o=cards.slice();for(let i=0;i<n;i++)take(g,k,o.splice(choose(g,k,o,T),1)[0])}
const RULES={TURNS,PLAYS,MOVES,OFFER,draft,HOOD_MAX,OUT,HAND_MAX,GROUND,UNITS,BLDS,ENHS,HQ,TIER,isUnit,isBld,isEnh,setBoard,board:()=>M,start,clone,rnd,hoods,levels,atHQ,inHood,crowd,stat,dug,far,reaches,sides,power,battle,targets,war,over,cardSpots,moveSpots,moveHoods,by,apply,offer,take,rest,loot,think,choose};
if(typeof module!=='undefined')module.exports=RULES;else root.RULES=RULES;
})(this);

/* Drawing the board: ground, turf, front line, pieces, names. Knows nothing about turns or input. */
'use strict';
const GANG=[{n:'The Family',c:'#e0365f',d:'#5c0f22',l:'#ff8ea6'},{n:'Santos-16',c:'#19d3c0',d:'#064d48',l:'#a5fff4'}];
const DARK='#161412';
const poly=(g,p)=>{g.beginPath();p.forEach(([x,y],i)=>i?g.lineTo(x,y):g.moveTo(x,y));g.closePath()};
// Placeholder shapes, one per job. Art's pieces replace these six functions.
const SHAPE=[
 g=>poly(g,[[1.05,0],[-.75,-.85],[-.35,0],[-.75,.85]]),
 g=>poly(g,[[0,-1.05],[1.05,0],[0,1.05],[-1.05,0]]),
 g=>{g.beginPath();g.moveTo(-.88,-.9);g.lineTo(.88,-.9);g.lineTo(.88,.1);g.quadraticCurveTo(.8,.75,0,1.1);g.quadraticCurveTo(-.8,.75,-.88,.1);g.closePath()},
 g=>poly(g,[0,1,2,3,4,5].map(i=>[Math.cos(i*Math.PI/3)*1.2,Math.sin(i*Math.PI/3)*1.2])),
 g=>{g.beginPath();for(const[x,y]of[[0,-.55],[-.6,.5],[.6,.5]]){g.moveTo(x+.52,y);g.arc(x,y,.52,0,7)}},
 g=>{g.beginPath();g.arc(0,0,.98,0,7);g.moveTo(.42,0);g.arc(0,0,.42,0,7,true)}];
const star=(g,s)=>{poly(g,[...Array(16)].map((_,i)=>[Math.sin(i*Math.PI/8)*s*(i%2?.36:.82),-Math.cos(i*Math.PI/8)*s*(i%2?.36:.82)]));g.fill()};
const cross=(g,s)=>{g.fillRect(-s*.22,-s*.65,s*.44,s*1.3);g.fillRect(-s*.65,-s*.22,s*1.3,s*.44)};
const chev=(g,s)=>{for(const o of[-.5,.1]){poly(g,[[s*o,-s*.6],[s*(o+.5),0],[s*o,s*.6]]);g.fill()}};
const dig=(g,s)=>{g.fillRect(-s*.18,-s*.8,s*.36,s*.8);poly(g,[[-s*.5,-s*.15],[s*.5,-s*.15],[0,s*.4]]);g.fill();g.fillRect(-s*.75,s*.5,s*1.5,s*.25)};
const MARK=[star,cross,chev];
function pips(g,l,y,s){if(l<2)return;for(let i=0;i<l;i++){const x=(i-(l-1)/2)*s*.62;g.fillStyle='#000';g.fillRect(x-s*.27,y-s*.27,s*.54,s*.54);g.fillStyle='#fff';g.fillRect(x-s*.17,y-s*.17,s*.34,s*.34)}}
function fighter(g,x,y,s,t,k,l=1){
  const G=GANG[k];g.save();g.translate(x,y);g.save();g.scale(s,s);if(t===0&&k===1)g.scale(-1,1);
  SHAPE[t](g);g.lineJoin='round';g.shadowColor=G.c;g.shadowBlur=s*1.6;g.lineWidth=.62;g.strokeStyle='#fff';g.stroke();g.shadowBlur=0;
  g.lineWidth=.3;g.strokeStyle=G.d;g.stroke();g.fillStyle=G.c;g.fill('evenodd');g.restore();pips(g,l,s*1.35,s);g.restore();
}
function square(g,x,y,s,k,l,mark,off){
  const G=GANG[k];g.save();g.translate(x,y);if(off)g.globalAlpha=.5;g.shadowColor=G.c;g.shadowBlur=off?0:s*1.4;g.fillStyle='#fff';g.fillRect(-s*1.18,-s*1.18,s*2.36,s*2.36);g.shadowBlur=0;
  g.fillStyle=G.d;g.fillRect(-s,-s,s*2,s*2);g.fillStyle=G.l;mark(g,s);pips(g,l,s*1.3,s);g.restore();
}
const hqMark=(g,s)=>{g.fillStyle='#fff';g.font=`${Math.round(s*1.15)}px Silkscreen`;g.textAlign='center';g.textBaseline='middle';g.fillText('HQ',s*.04,s*.02)};
// one picture per kind of piece, drawn once and reused
const SPR=new Map();
function sprite(key,s,f){const id=key+'|'+Math.round(s*10);let c=SPR.get(id);if(!c){if(SPR.size>300)SPR.clear();c=document.createElement('canvas');c.width=c.height=Math.ceil(s*7);const g=c.getContext('2d');f(g,c.width/2,c.width/2,s);SPR.set(id,c)}return c}
const stamp=(g,c,x,y)=>g.drawImage(c,Math.round(x-c.width/2),Math.round(y-c.height/2));
// a card's picture
function cardPic(c,k=0){const e=document.createElement('canvas');e.width=e.height=96;const g=e.getContext('2d');
  if(c<6)fighter(g,48,48,28,c,k);else if(c<9)square(g,48,48,28,k,1,MARK[c-6]);else{g.translate(48,48);g.fillStyle='#24221f';[dig,chev,star,cross][c-9](g,40)}return e}

const Board={
  load(b,img){this.b=b;this.img=img;this.tags=null;this.cam=null;this.own=Array(b.hoods.length).fill(-2);
    this.paths=b.hoods.map(h=>{const p=new Path2D();for(const r of h.rings){for(let i=0;i<r.length;i+=2)i?p.lineTo(r[i],r[i+1]):p.moveTo(r[i],r[i+1]);p.closePath()}return p});
    const c=this.base=document.createElement('canvas');c.width=b.w;c.height=b.h;const g=c.getContext('2d');g.drawImage(img,0,0);g.globalCompositeOperation='lighter';g.globalAlpha=.4;g.drawImage(img,0,0);g.globalAlpha=1;g.globalCompositeOperation='source-over';
    this.front=document.createElement('canvas');this.front.width=b.w;this.front.height=b.h;this.cv=document.getElementById('c');this.size()},
  // three fixed zoom levels: the whole district, then twice and four times as close
  ZOOM:[1,2,4],
  size(){const r=this.cv.getBoundingClientRect(),d=this.d=Math.min(3,devicePixelRatio||1);this.cssW=r.width;this.cssH=r.height;const W=this.cv.width=Math.max(1,Math.round(r.width*d)),H=this.cv.height=Math.max(1,Math.round(r.height*d));
    const D=this.b.box;this.fit=Math.min(W/(D[2]-D[0]),H/(D[3]-D[1]));this.unit=Math.min(W/1480,H/950)*16.1;this.tags=null;this.pan=null;const c=this.cam;this.put(c?c.l:0,c?c.x:0,c?c.y:0)},
  spot(l,x,y){const D=this.b.box,z=this.fit*this.ZOOM[l],w=this.cv.width/z/2,h=this.cv.height/z/2,lim=(v,a,b,r)=>b-a<2*r?(a+b)/2:Math.max(a+r,Math.min(b-r,v));return{l,s:this.ZOOM[l],x:lim(x,D[0],D[2],w),y:lim(y,D[1],D[3],h)}},
  set(c){this.cam=c;this.z=this.fit*c.s;this.ox=this.cv.width/2-c.x*this.z;this.oy=this.cv.height/2-c.y*this.z;this.u=this.unit*c.s**.45;this.still=null},
  put(l,x,y){this.pan=null;this.set(this.spot(l,x,y))},
  go(l,x,y,ms=420){this.pan={a:{...this.cam},b:this.spot(l,x,y),t:performance.now(),ms}},
  tick(){const p=this.pan;if(!p)return false;let f=Math.min(1,(performance.now()-p.t)/p.ms);if(f>=1){this.pan=null;this.set(p.b);return false}f=f*f*(3-2*f);const m=(a,b)=>a+(b-a)*f;this.set({l:p.b.l,s:Math.exp(m(Math.log(p.a.s),Math.log(p.b.s))),x:m(p.a.x,p.b.x),y:m(p.a.y,p.b.y)});return true},
  slide(dx,dy){const c=this.cam;this.pan=null;this.set(this.spot(c.l,c.x-dx*this.d/this.z,c.y-dy*this.d/this.z))},
  mapAt(x,y){return[(x*this.d-this.ox)/this.z,(y*this.d-this.oy)/this.z]},
  X(x){return x*this.z+this.ox},Y(y){return y*this.z+this.oy},
  // turf: only the hoods that changed hands are repainted
  turf(own){const k0=this.b.k,g=this.base.getContext('2d');let ch=false;own.forEach((k,i)=>{if(this.own[i]===k)return;ch=true;this.own[i]=k;const p=this.paths[i];
      g.save();g.clip(p,'evenodd');g.drawImage(this.img,0,0);if(k<0){g.fillStyle='rgba(22,20,18,.2)';g.fill(p,'evenodd')}
      else{const G=GANG[k];g.fillStyle=G.c+'16';g.fill(p,'evenodd');g.strokeStyle=G.c;g.shadowColor=G.c;for(const[w,a,b]of[[34,.16,26],[20,.3,14],[9,1,0]]){g.globalAlpha=a;g.lineWidth=w*k0;g.shadowBlur=b*k0;g.stroke(p)}}g.restore()});
    if(ch){g.strokeStyle=DARK;g.lineWidth=2.5*k0;for(const p of this.paths)g.stroke(p);this.still=null;
      const f=this.front.getContext('2d');f.clearRect(0,0,this.b.w,this.b.h);for(const[col,w0]of[[DARK,14],['#fff',8]]){f.fillStyle=col;const w=Math.round(w0*k0);for(const[p,q,l]of this.b.borders){if(own[p]<0||own[q]<0||own[p]===own[q])continue;for(let i=0;i<l.length;i+=2)f.fillRect(Math.round(l[i]-w/2),Math.round(l[i+1]-w/2),w,w)}}}},
  layer(){if(this.still)return this.still;const c=this.still=this.keep||(this.keep=document.createElement('canvas'));if(c.width!==this.cv.width||c.height!==this.cv.height){c.width=this.cv.width;c.height=this.cv.height}const g=c.getContext('2d'),{z,b}=this;
    g.fillStyle='#1b1a18';g.fillRect(0,0,c.width,c.height);g.imageSmoothingEnabled=z<1;g.imageSmoothingQuality='high';g.drawImage(this.base,this.ox,this.oy,b.w*z,b.h*z);g.drawImage(this.front,this.ox,this.oy,b.w*z,b.h*z);
    return c},
  hoodAt(x,y){const g=this.cv.getContext('2d'),X=(x*this.d-this.ox)/this.z,Y=(y*this.d-this.oy)/this.z;g.save();g.setTransform(1,0,0,1,0,0);const i=this.paths.findIndex(p=>g.isPointInPath(p,X,Y,'evenodd'));g.restore();return i},
  // names keep clear of pieces, and stay where they were unless something lands on them
  names(g,boxes){const{z,ox,oy,u,d,b}=this,fs=this.fs=Math.max(8*d,Math.round(u*1.4)),old=this.tags,tags=[];
    const B=q=>[this.X(q[0]),this.Y(q[1])],over=(x,y,w,h,a,c,e,f)=>Math.max(0,Math.min(x+w,a+e)-Math.max(x-w,a-e))*Math.max(0,Math.min(y+h,c+f)-Math.max(y-h,c-f))/(4*Math.min(w*h,e*f)||1);
    g.font=fs+'px Silkscreen';b.hoods.forEach((h,i)=>{const w=h.name.split(' '),L=w.length>2?[w.slice(0,-1).join(' '),w.at(-1)]:h.name.length>12&&w.length>1?w:[h.name];
      const w2=Math.max(...L.map(t=>g.measureText(t).width))/2+fs*.2,h2=L.length*fs*.52+fs*.1;
      const cost=(x,y)=>{let v=0;for(const q of boxes)v+=over(x,y,w2,h2,...q)*30;for(const q of tags)v+=over(x,y,w2,h2,...B(q.at),q.w,q.h)*60;return v};
      let best=null;const was=old&&B(old[i].at);if(was&&cost(...was)<1.2)best=[0,...was];
      else for(let dy=-8;dy<=8;dy+=.8)for(let dx=-7.5;dx<=7.5;dx+=.94){const x=this.X(h.c[0])+dx*u,y=this.Y(h.c[1])+dy*u;let v=Math.hypot(dx,dy)*.32+cost(x,y);if(best&&v>=best[0])continue;
        for(const sx of[-1,0,1])for(const sy of[-1,1])if(!g.isPointInPath(this.paths[i],(x+sx*w2-ox)/z,(y+sy*h2-oy)/z,'evenodd'))v+=1.6;if(!best||v<best[0])best=[v,x,y]}
      tags.push({L,at:[(best[1]-ox)/z,(best[2]-oy)/z],w:w2,h:h2})});this.tags=tags},
  drawNames(g){const fs=this.fs;g.font=fs+'px Silkscreen';g.textAlign='center';g.textBaseline='middle';g.lineJoin='round';g.lineWidth=fs*.34;g.strokeStyle=DARK;g.fillStyle='#fff';
    for(const{L,at}of this.tags)L.forEach((t,i)=>{const x=this.X(at[0]),y=this.Y(at[1])+(i-(L.length-1)/2)*fs*1.02;g.strokeText(t,x,y);g.fillText(t,x,y)})}
};

/* Turns, touch controls and messages. YOU is side 0, the rival is side 1. */
'use strict';
{
const R=RULES,$=i=>document.getElementById(i),YOU=0,RIV=1,SAVE='coldblock-trial-turf-2';
const LIKES=['parks','packed streets','open streets','water','main roads'];
let g=null,M,pk=[],home=null,sel=null,aim=null,undo=[],anim=[],flash=null,marks=[],hits=[],msg=null,busy=false,fast=false,tips=false,links=null,down=null,raf=0,shown=null;
const store={get(k){try{return localStorage.getItem(k)}catch{return null}},set(k,v){try{localStorage.setItem(k,v)}catch{}}};
const save=()=>store.set(SAVE,JSON.stringify(g));
const hood=h=>Board.b.hoods[h].name,plural=(n,w)=>n+' '+w+(n===1?'':'s');
const cardName=c=>R.isUnit(c)?R.UNITS[c].n:R.isBld(c)?R.BLDS[c-6].n:R.ENHS[c-9].n;
const cardText=c=>{if(R.isUnit(c)){const u=R.UNITS[c];return[`${u.hp} HP, ${u.at} Attack`,`Moves ${u.mv}, likes ${LIKES[u.likes]}`]}return R.isBld(c)?[`+10% ${R.BLDS[c-6].s} here and next door`]:[R.ENHS[c-9].d]};
const list=U=>{const n={};for(const u of U){const s=R.UNITS[u.t].n+(u.l>1?' '+u.l:'');n[s]=(n[s]||0)+1}return Object.entries(n).map(([s,c])=>c>1?`${s} x${c}`:s).join(', ')};
const mine=()=>g.phase==='play'&&!busy;

// ---- the panel
function el(tag,cls,text){const e=document.createElement(tag);if(cls)e.className=cls;if(text!==undefined)e.textContent=text;return e}
function say(title,lines=[],{who,btn,go,nodes=[]}={}){msg={title,lines,who,btn,go,nodes};panel()}
function panel(){
  $('when').textContent=`Turn ${g.rd} of ${R.TURNS}`;$('left').textContent=`${M.need} to win`;
  const n=[R.hoods(g,0),R.hoods(g,1)],e=M.H-n[0]-n[1];$('ny').textContent=n[0];$('nr').textContent=n[1];
  $('bar').innerHTML='<i class="y"></i>'.repeat(n[0])+'<i></i>'.repeat(e)+'<i class="r"></i>'.repeat(n[1]);$('note').replaceChildren(el('span','',g.phase==='play'?plural(g.pl,'card')+' left':g.phase==='rival'?'Rival’s turn':g.phase==='draft'?'New turn':''),el('span','',g.phase==='play'?plural(g.mv,'move')+' left':''));
  const I=$('info'),keep=I.scrollTop;I.replaceChildren();
  if(msg){I.append(el('h2',msg.who===undefined?'':msg.who?'riv':'you',msg.title));for(const l of msg.lines)I.append(el('p','',l));I.append(...msg.nodes);}
  I.scrollTop=shown===msg?keep:0;shown=msg;
  if(g.phase==='draft'&&!busy){const G=el('div','picks');g.offer.forEach((c,i)=>{const b=el('button','pick'+(pk.includes(i)?' on':''));b.append(cardPic(c),el('span','',cardName(c)));b.onclick=()=>tapPick(i);G.append(b)});I.prepend(G)}
  const H=$('hand');H.replaceChildren();H.style.gridTemplateColumns=g.s[YOU].hand.length>3?"repeat(4,1fr)":"";H.className=mine()&&g.pl?'':'no';
  g.s[YOU].hand.forEach((c,i)=>{const b=el('button',sel&&sel.card===i?'on':'');b.append(cardPic(c),el('span','',cardName(c).replace(' building',' bldg')));b.dataset.i=i;H.append(b)});
  const btn=msg&&msg.btn;$('do').hidden=!btn;$('undo').hidden=$('end').hidden=!!btn;if(btn){$('do').textContent=btn;$('do').onclick=msg.go}
  $('btns').style.display=btn||g.phase==='play'||g.phase==='rival'?'':'none';$('undo').disabled=!undo.length||busy;$('end').disabled=!mine();$('end').className='go '+(g.pl||g.mv?'wait':'you');
}
const hint=()=>say('Your turn',[g.pl?g.mv?'Play cards. Tap a fighter to move it, or a rival piece to attack.':'Play a card, or end your turn.':g.mv?'Tap a fighter to move it, or a rival piece to attack.':'Nothing left to do. End your turn.'],{who:YOU});
const refresh=()=>{Board.turf(g.ow);panel();draw()};

// ---- turns
function newGame(seed){g=R.start(seed??(Math.random()*2**31|0));g.v=2;g.board=Board.b.id;g.phase='draft';g.offer=R.offer(g);g.pl=g.mv=0;reset();save();Board.put(0,0,0);pickMsg(`Take ${Board.b.name}`);refresh()}
function pickMsg(title){pk=[];msg={title:title||`Choose ${R.PLAYS} of ${R.OFFER}`,lines:[title?`Choose ${R.PLAYS} of ${R.OFFER} free cards.`:'Tap a card to read it.'],who:YOU,nodes:[]}}
function tapPick(i){pk=pk.includes(i)?pk.filter(x=>x!==i):[...pk.slice(pk.length>=R.PLAYS?1:0),i];const c=g.offer[i];say(cardName(c),[...cardText(c),...(R.isUnit(c)?[R.UNITS[c].does+'.']:[])],{who:YOU,btn:pk.length===R.PLAYS?`Take these ${R.PLAYS}`:undefined,go:draft})}
function reset(){sel=aim=links=flash=null;undo=[];anim=[];marks=[];busy=fast=false}
function draft(){undo.push(JSON.stringify(g));for(const i of pk)R.take(g,YOU,g.offer[i]);pk=[];g.phase='play';g.offer=null;g.pl=R.PLAYS;g.mv=R.MOVES;save();hint();refresh()}
function back(){if(!undo.length||busy)return;g=JSON.parse(undo.pop());sel=aim=links=null;marks=[];save();if(g.phase==='play')hint();else pickMsg();refresh()}
function endTurn(){if(!mine())return;goHome();sel=aim=links=null;undo=[];g.phase='rival';save();rival()}
const wait=ms=>new Promise(r=>{const t0=performance.now(),f=()=>fast||performance.now()-t0>=ms?r():setTimeout(f,30);f()});
async function rival(){
  busy=true;fast=false;marks=[];const log=[],T=g;let pl=R.PLAYS,mv=R.MOVES;
  R.draft(g,RIV,R.offer(g));say('Santos-16 is thinking',['Tap the board to speed up.'],{who:RIV});draw();await wait(500);
  for(let q=0;q<R.PLAYS+R.MOVES;q++){
    if(g!==T)return;const a=R.think(g,RIV,pl>0,mv>0);if(a.t==='pass')break;
    let line;if(a.t==='play'||a.t==='up')pl--;else mv--;
    if(a.t==='attack'){links=linksFor(RIV,a);look(a.p);say(a.hq?'Santos-16 attacks your HQ':`Santos-16 attacks ${hood(M.hood[a.p])}`,[],{who:RIV});draw();await wait(1100);if(g!==T)return;const r=strike(RIV,a);line=r.short;say(r.title,r.lines,{who:r.won});draw();await wait(2200);goHome()}
    else{const was=a.t==='move'?{...R.by(g,RIV,a.id)}:null,c=a.i===undefined?-1:g.s[RIV].hand[a.i],empty=a.p!==undefined&&g.ow[M.hood[a.p]]<0;R.apply(g,RIV,a);const p=a.p??R.by(g,RIV,a.id).p;
      line=a.t==='move'?`Moved a ${R.UNITS[was.t].n} to ${hood(M.hood[p])}`:a.t==='play'?`${empty?'Claimed':'Placed a '+cardName(c)+' in'} ${hood(M.hood[p])}${empty?' with a '+cardName(c):''}`:R.isEnh(c)?`Gave a ${R.UNITS[R.by(g,RIV,a.id).t].n} ${cardName(c)}`:`Levelled up a ${cardName(c)}`;
      if(was)anim.push({id:a.id,from:was.p,t0:performance.now()});marks.push(p);if(Board.cam.l&&!onScreen(p))Board.go(Board.cam.l,...M.xy[p]);say(line,[],{who:RIV});Board.turf(g.ow);draw();await wait(900)}
    log.push(line);links=null;const w=R.over(g);if(w)return finish(w);
  }
  if(g!==T)return;busy=false;links=null;
  if(g.rd===R.TURNS){g.phase='war';save();say('The final War',['Turn 15 is over. One battle for the district. Fighters still out miss it.',`Hoods and levels add ${2*(R.hoods(g,0)+R.levels(g,0))}% to you and ${2*(R.hoods(g,1)+R.levels(g,1))}% to Santos-16.`],{btn:'Start the War',go:finalWar});return refresh()}
  g.rd++;R.rest(g);g.phase='draft';g.offer=R.offer(g);
  g.news=log.length?log:['Nothing. It passed.'];save();news();
}
function news(){busy=true;say('Santos-16 this turn',g.news,{who:RIV,btn:'Your turn',go:()=>{busy=false;marks=[];g.news=null;save();pickMsg();refresh()}});refresh()}
function finalWar(){const r={};const w=R.war(g,r);flash={p:r.p,t0:performance.now()};g.war=r.sum?[`Yours: ${plural(r.n[0],'fighter')}, ${r.sum[0].hp} HP, ${r.sum[0].at} Attack.`,`Theirs: ${plural(r.n[1],'fighter')}, ${r.sum[1].hp} HP, ${r.sum[1].at} Attack.`]:[];finish({w,how:'war'})}
function finish(w){busy=false;sel=aim=links=null;undo=[];g.won=w;g.phase='over';save();result()}
function result(){const{w,how}=g.won,me=w===YOU;const last=g.lastLines||[];
  const why=how==='turf'?[`${me?'You hold':'Santos-16 holds'} ${R.hoods(g,w)} of ${M.H} hoods.`]:how==='hq'?[me?'You won a battle at the Santos-16 HQ.':'Santos-16 won a battle at your HQ.',...last]:[me?'You won the final War.':'Santos-16 won the final War.',...(g.war||[])];
  say(me?`${Board.b.name} is yours`:`Santos-16 takes ${Board.b.name}`,why,{who:w,btn:'New game',go:chooser});refresh()}

// ---- battles
function linksFor(k,t){const S=R.sides(g,k,t.p,t.hq);return{p:t.p,lines:[...S.A.map(u=>[u.p,k]),...S.D.map(u=>[u.p,1-k])],n:[S.A.length,S.D.length],S}}
function strike(k,a){                                          // fights it, moves the pieces, and writes the report
  const h=M.hood[a.p],pos=new Map();for(const s of g.s)for(const u of s.u)pos.set(u.id,u.p);const before=k=>g.s[k].u.length;
  const S=R.sides(g,k,a.p,a.hq),A=list(S.A),D=list(S.D),r=R.apply(g,k,a),w=r.win?k:1-k,me=w===YOU,where=a.hq?(k===YOU?'the Santos-16 HQ':'your HQ'):hood(h);
  for(const s of g.s)for(const u of s.u)if(pos.get(u.id)!==u.p)anim.push({id:u.id,from:pos.get(u.id),t0:performance.now()+250});
  flash={p:a.p,t0:performance.now()};marks.push(a.p);Board.turf(g.ow);
  const lines=[],yours=k===YOU?[A,r.sa]:[D+(a.hq?(D?', ':'')+'HQ':''),r.sd],theirs=k===YOU?[D+(a.hq?(D?', ':'')+'HQ':''),r.sd]:[A,r.sa];
  if(r.empty)lines.push(k===YOU?'Nobody was there to defend it.':'You had nobody close enough to defend it.');
  else{lines.push(`Yours: ${yours[0]}. ${yours[1].hp} HP, ${yours[1].at} Attack.`,`Theirs: ${theirs[0]}. ${theirs[1].hp} HP, ${theirs[1].at} Attack.`);const L=r.win?r.D:r.A;if(L.length)lines.push(`${me?'Theirs':'Yours'} are out for ${R.OUT} turns.`)}
  if(r.took!==undefined&&!r.empty)lines.push(k===YOU?`You take ${hood(h)}.`:`You lose ${hood(h)}.`);
  if(!r.empty&&!g.looted){const c=R.loot(g,w);if(c!==null)lines.push(me?`First battle: you take a ${cardName(c)} card.`:`First battle: Santos-16 takes a ${cardName(c)} card.`)}
  g.lastLines=lines.slice(0,2);
  const title=r.empty?(k===YOU?`You take ${hood(h)}`:`Santos-16 takes ${hood(h)}`):me?`You win at ${where}`:`You lose at ${where}`;
  return{title,lines,won:w,short:r.empty?`Took ${hood(h)}, undefended`:`Attacked ${where} and ${w===RIV?'won':'lost'}`};
}
function attack(t){if(!mine()||!g.mv)return;g.mv--;sel=links=aim=null;undo=[];marks=[];look(t.p);setTimeout(goHome,2600);const r=strike(YOU,{t:'attack',p:t.p,hq:t.hq});save();const w=R.over(g);if(w)return finish(w);say(r.title,r.lines,{who:r.won});refresh()}

// ---- choosing things
function spots(){                                              // where the selected card or fighter can go
  if(!sel||!mine())return[];
  if(sel.card!==undefined){if(!g.pl)return[];const S=R.cardSpots(g,YOU,g.s[YOU].hand[sel.card]);return[...S.posts.map(p=>({p})),...S.on.map(id=>({id,p:R.by(g,YOU,id).p}))]}
  if(sel.unit!==undefined&&g.mv){const u=R.by(g,YOU,sel.unit);return R.moveSpots(g,YOU,u).map(p=>({p}))}
  return[];
}
const wants=()=>{if(!sel)return-1;const t=sel.card!==undefined?g.s[YOU].hand[sel.card]:sel.unit!==undefined?R.by(g,YOU,sel.unit).t:9;return t<6?R.UNITS[t].likes:-1};
function act(a){undo.push(JSON.stringify(g));const from=a.t==='move'?R.by(g,YOU,a.id).p:null,c=a.i===undefined?-1:g.s[YOU].hand[a.i],new_=a.p!==undefined&&g.ow[M.hood[a.p]]<0;R.apply(g,YOU,a);if(from!==null)anim.push({id:a.id,from,t0:performance.now()});
  if(a.t==='move')g.mv--;else g.pl--;sel=aim=links=null;marks=[];save();const w=R.over(g);if(w)return finish(w);
  const h=a.p!==undefined?hood(M.hood[a.p]):'';const x=a.p===undefined?R.by(g,YOU,a.id):null;
  hint();msg.lines.unshift(a.t==='move'?`Moved to ${h}.`:a.t==='play'?new_?`Claimed ${h}.`:`${cardName(c)} placed in ${h}.`:R.isEnh(c)?`${R.UNITS[x.t].n} has ${cardName(c)}.`:`${cardName(c)} is now level ${x.l}.`);msg.title=g.pl||g.mv?'Your turn':'Turn complete';refresh()}
function commit(s){if(sel.card!==undefined)act(s.id!==undefined?{t:'up',i:sel.card,id:s.id}:{t:'play',i:sel.card,p:s.p});else act({t:'move',id:sel.unit,p:s.p})}
function pickCard(i){if(!mine())return;if(!g.pl)return say('No cards left',[`You play ${R.PLAYS} cards a turn.`]);sel=sel&&sel.card===i&&!down?null:{card:i};links=null;if(!sel){hint();return refresh()}describeCard(g.s[YOU].hand[i]);refresh()}
function describeCard(c){const S=R.cardSpots(g,YOU,c),L=[...cardText(c)];if(R.isUnit(c))L.push(R.UNITS[c].does+'.');L.push(R.isEnh(c)?'Tap the fighter who gets it.':S.on.length?'Tap a spot, or one you have to level it up.':S.posts.length?'Tap a white spot to place it.':'There is no room for it right now.');say(cardName(c),L,{who:YOU})}
function lookUnit(k,u){
  const s=R.stat(g,k,u),U=R.UNITS[u.t],h=M.hood[u.p],d=R.dug(u),L=[`${Math.round(s.hp)} HP, ${Math.round(s.at)} Attack, ${Math.round(s.sp)} Speed`];
  if(u.o)L.push(`Back in ${plural(u.o,'turn')}.`);else if(R.atHQ(g,k,u))L.push('At HQ.');else L.push(M.ground[u.p]===U.likes?`${R.GROUND[M.ground[u.p]]}: +25%`:`${R.GROUND[M.ground[u.p]]}. Likes ${LIKES[U.likes]}.`);
  const q=['DIG IN','Speed','Attack','HP'].flatMap((n,i)=>u.m[i]?[n+(u.m[i]>1?' x'+u.m[i]:'')]:[]);if(q.length)L.push('Has '+q.join(', ')+'.');if(u.v)L.push(`${plural(u.v,'battle')} won: +${5*u.v}%`);
  if(d&&!u.o&&!R.atHQ(g,k,u))L.push(`Dug in: +${Math.round(d*100)}% in defence`);return{title:U.n+(u.l>1?', level '+u.l:''),lines:L};
}
function pickUnit(id){const u=R.by(g,YOU,id);sel={unit:id};links=null;const i=lookUnit(YOU,u);
  if(!u.o){if(!R.atHQ(g,YOU,u)){const S=R.sides(g,RIV,u.p,0);i.lines.push(S.A.length?`If attacked here: ${S.D.length} of yours, ${S.A.length} of theirs.`:'No rival can reach it.')}i.lines.push(mine()?g.mv?`Moves up to ${plural(R.UNITS[u.t].mv,'hood')}. Tap a white spot.`:'No moves left this turn.':'')}
  say(i.title,i.lines.filter(Boolean),{who:YOU});draw()}
function pickTarget(t,u){                                      // a rival piece, an undefended hood or the rival HQ
  sel={target:t};const T=R.targets(g,YOU).find(x=>x.p===t.p&&!!x.hq===!!t.hq),i=u?lookUnit(RIV,u):t.hq?{title:'Santos-16 HQ',lines:[`${R.HQ.hp} HP, ${R.HQ.at} Attack.`,'Win a battle here and you win the district.']}:{title:hood(t.h),lines:['Santos-16 turf, nobody in it.']};
  links=linksFor(YOU,t);let btn;const can=T&&links.n[0];
  if(!can)i.lines.push('None of yours can reach it.'),links=null;else{i.lines.push(`Joining: ${links.n[0]} yours, ${links.n[1]} theirs${t.hq?' and the HQ':''}`);
    if(tips){const S=links.S,a=R.power(S.a),d=R.power(S.d),q=S.d.length?a*a*.9/(d*d):9;i.lines.push('Tip: '+(q>1.35?'you should win.':q>.8?'too close to call.':'you should lose.'))}
    if(mine()){if(g.mv)btn=t.open&&!links.n[1]?'Take it (1 move)':'Attack (1 move)';else i.lines.push('No moves left this turn.')}}
  const nodes=t.hq?[chips(RIV)]:[];say(i.title,i.lines,{who:RIV,btn,go:()=>attack(t),nodes});draw()}
function chips(k,on){const C=el('div','chips');for(const u of g.s[k].u.filter(u=>R.atHQ(g,k,u)).sort((a,b)=>a.o-b.o)){const b=el('button',(on&&on.has(u.id)?'on ':'')+(u.o?'out':''));b.append(cardPic(u.t,k),R.UNITS[u.t].n+(u.l>1?' '+u.l:'')+(u.o?`, ${plural(u.o,'turn')}`:''));
    b.onclick=()=>{if(k===RIV){const i=lookUnit(k,u);return say(i.title,i.lines,{who:RIV})}if(on&&on.has(u.id))act({t:'up',i:sel.card,id:u.id});else pickUnit(u.id)};C.append(b)}return C}
function pickHQ(){const on=sel&&sel.card!==undefined?new Set(spots().filter(s=>s.id!==undefined).map(s=>s.id)):null;if(!on)sel=null;links=null;const n=g.s[YOU].u.filter(u=>R.atHQ(g,YOU,u)).length;
  say('Your HQ',[`${R.HQ.hp} HP, ${R.HQ.at} Attack. Lose a battle here and you lose.`,n?on&&on.size?'Tap who gets the card.':'Tap a fighter to move it out.':'Nobody is here.'],{who:YOU,nodes:[chips(YOU,on)]});draw()}
function pickBld(k,b){const off=g.ow[M.hood[b.p]]!==k;sel=null;links=null;say(R.BLDS[b.t].n+(b.l>1?', level '+b.l:''),[`+${10*b.l}% ${R.BLDS[b.t].s} for ${k?'Santos-16':'your'} fighters here and next door.`,...(off?['Off: its hood is in other hands.']:[])],{who:k});draw()}
function pickHood(h){const k=g.ow[h],T=mine()&&R.targets(g,YOU).find(t=>t.open&&t.h===h);if(k===RIV&&!R.inHood(g,RIV,h).length&&M.hood[g.s[RIV].hq]!==h)return pickTarget(T||{p:M.posts[h][0],hq:0,h,open:1});
  sel=null;links=null;const n=k<0?0:R.inHood(g,k,h).length;say(hood(h),[k<0?'Empty. Put a fighter here to claim it.':`Held by ${GANG[k].n}. ${plural(n,'fighter')} here.`],{who:k<0?undefined:k});draw()}

// ---- the camera: three levels, by pinch, double tap or wheel; a drag pans
const fingers=new Map();let pinch=1,last=null,wheel=0;
const gap=()=>{const[a,b]=[...fingers.values()];return Math.hypot(a[0]-b[0],a[1]-b[1])||1};
function zoom(by,x,y){const l=Math.max(0,Math.min(2,Board.cam.l+by));if(l===Board.cam.l)return;const[mx,my]=Board.mapAt(x,y),k=Board.ZOOM[l]*Board.fit;home=null;Board.go(l,mx+(Board.cv.width/2-x*Board.d)/k,my+(Board.cv.height/2-y*Board.d)/k);draw()}
const onScreen=p=>{const x=Board.X(M.xy[p][0]),y=Board.Y(M.xy[p][1]),m=40*Board.d;return x>m&&y>m&&x<Board.cv.width-m&&y<Board.cv.height-m};
function look(p){if(!home)home={...Board.cam};Board.go(1,...M.xy[p])}         // battles are watched at the second level
function goHome(){if(!home)return;const h=home;home=null;Board.go(h.l,h.x,h.y,520);draw()}

// ---- touch and mouse
const at=e=>{const r=$('c').getBoundingClientRect();return[e.clientX-r.left,e.clientY-r.top]};
const spotNear=(x,y,max)=>{let m=max,b=null;for(const s of spots()){const q=Math.hypot(Board.X(M.xy[s.p][0])/Board.d-x,Board.Y(M.xy[s.p][1])/Board.d-y);if(q<m){m=q;b=s}}return b&&{...b,q:m}};
function setAim(s){if((aim&&aim.p)===(s&&s.p)&&(aim&&aim.id)===(s&&s.id))return;aim=s;if(s&&s.id===undefined&&msg){const w=wants(),gr=M.ground[s.p];$('info').replaceChildren(el('h2','you',hood(M.hood[s.p])),el('p','',R.GROUND[gr]+(w===gr?': +25% HP and Attack':'')),el('p','',g.ow[M.hood[s.p]]<0?'Claims this hood.':''))}draw()}
$('c').addEventListener('pointerdown',e=>{
  if(busy){fast=true;return}const[x,y]=at(e);$('c').setPointerCapture(e.pointerId);fingers.set(e.pointerId,[x,y]);if(fingers.size===2){down=aim=last=null;pinch=gap();return draw()}if(fingers.size>2)return;down={x,y,px:x,py:y,touch:e.pointerType!=='mouse',moved:false,board:true};
  let n=null,m=30;for(const h of hits){const q=Math.max(0,Math.hypot(h.x-x,h.y-y)-(h.k==='hq'?6:0));if(q<m){m=q;n=h}}
  const s=spotNear(x,y,24);down.spot=s&&s.q<=m+(s.id!==undefined?6:0)?s:null;down.hit=n;
  if(down.spot)setAim(down.spot);else if(n&&n.k==='unit'&&n.side===YOU&&mine()&&!(sel&&sel.card!==undefined)){down.fresh=true;pickUnit(n.o.id)}
});
$('c').addEventListener('pointermove',e=>{const[x,y]=at(e);if(fingers.has(e.pointerId))fingers.set(e.pointerId,[x,y]);
  if(fingers.size===2){const q=gap(),r=q/pinch;if(r>1.3||r<.77){const[a,b]=[...fingers.values()];zoom(r>1?1:-1,(a[0]+b[0])/2,(a[1]+b[1])/2);pinch=q}return}if(!down){if(e.pointerType==='mouse'&&sel&&spots().length)setAim(spotNear(x,y,26));return}
  if(!down.moved&&Math.hypot(x-down.x,y-down.y)<9)return;down.moved=true;if(!down.spot&&!down.fresh){home=null;Board.slide(x-down.px,y-down.py);down.px=x;down.py=y;down.slid=true;return draw()}
  down.gx=x;down.gy=y-(down.touch?26:0);setAim(spotNear(x,down.gy,40));draw()});
const up=e=>{fingers.delete(e.pointerId);if(!down)return;if(down.slid){down=last=null;return draw()}
  {const[x,y]=at(e),t=performance.now();if(!down.moved&&!down.spot&&last&&t-last.t<330&&Math.hypot(x-last.x,y-last.y)<34){last=down=null;return zoom(Board.cam.l<2?1:-2,x,y)}last=down.moved||down.spot?null:{x,y,t}}
  const D=down;down=null;const s=aim;aim=null;if(D.moved||D.spot){if(s&&sel&&mine())return commit(s);if(sel&&sel.unit!==undefined)pickUnit(sel.unit);else if(sel&&sel.card!==undefined)describeCard(g.s[YOU].hand[sel.card]);return refresh()}
  if(D.fresh||!D.board)return draw();const h=D.hit;
  if(!h){const[x,y]=at(e),i=Board.hoodAt(x,y);if(i>=0)return pickHood(i),panel();sel=null;links=null;if(g.phase==='play')hint();return refresh()}
  if(h.k==='hq')h.side===YOU?pickHQ():pickTarget({p:g.s[RIV].hq,hq:1,h:M.hood[g.s[RIV].hq]});
  else if(h.k==='bld')pickBld(h.side,h.o);else if(h.side===RIV)pickTarget({p:h.o.p,hq:0,h:M.hood[h.o.p]},h.o);else pickUnit(h.o.id);panel()};
$('c').addEventListener('pointerup',up);$('c').addEventListener('pointercancel',e=>{fingers.delete(e.pointerId);down=aim=null;draw()});
$('c').addEventListener('wheel',e=>{e.preventDefault();const t=performance.now();if(t-wheel<380||Math.abs(e.deltaY)<4)return;wheel=t;zoom(e.deltaY<0?1:-1,...at(e))},{passive:false});
$('hand').addEventListener('pointerdown',e=>{const b=e.target.closest('button');if(!b||!mine())return;const i=+b.dataset.i,was=sel&&sel.card===i;$('hand').setPointerCapture(e.pointerId);if(!was){down={};pickCard(i)}down={x:at(e)[0],y:at(e)[1],touch:e.pointerType!=='mouse',moved:false,was};if(!g.pl)down=null});
$('hand').addEventListener('pointermove',e=>{if(!down)return;const[x,y]=at(e);if(!down.moved&&Math.hypot(x-down.x,y-down.y)<9)return;down.moved=true;down.gx=x;down.gy=y-(down.touch?26:0);setAim(x>0?spotNear(x,down.gy,44):null);draw()});
$('hand').addEventListener('pointerup',e=>{if(!down)return;const D=down,s=aim;down=aim=null;if(D.moved){if(s&&sel&&mine())return commit(s);if(sel&&sel.card!==undefined)describeCard(g.s[YOU].hand[sel.card])}else if(D.was){sel=null;hint()}refresh()});
$('hand').addEventListener('pointercancel',()=>{down=aim=null;draw()});
$('hand').addEventListener('keydown',e=>{const b=e.target.closest('button');if(b&&(e.key==='Enter'||e.key===' ')){e.preventDefault();pickCard(+b.dataset.i)}});
$('undo').onclick=back;$('end').onclick=endTurn;

// ---- drawing the pieces
function draw(){if(!raf)raf=requestAnimationFrame(frame)}
function frame(now){
  raf=0;if(!g)return;const moving=Board.tick(),cv=Board.cv,c=cv.getContext('2d'),{u,d}=Board,X=p=>Board.X(M.xy[p][0]),Y=p=>Board.Y(M.xy[p][1]),t0=performance.now();let more=moving;
  c.setTransform(1,0,0,1,0,0);c.drawImage(Board.layer(),0,0);
  const P=u*1.12,Q=u*1.05,boxes=[];hits=[];anim=anim.filter(a=>t0<a.t0+380);if(anim.length)more=true;
  const S=spots(),want=wants(),pos=(x)=>{const a=anim.find(a=>a.id===x.id);if(!a)return[X(x.p),Y(x.p)];let f=Math.max(0,Math.min(1,(t0-a.t0)/380));f=f*f*(3-2*f);return[X(a.from)+(X(x.p)-X(a.from))*f,Y(a.from)+(Y(x.p)-Y(a.from))*f]};
  for(const s of g.s){boxes.push([X(s.hq),Y(s.hq),u*2.5,u*2.5]);for(const b of s.b)boxes.push([X(b.p),Y(b.p),Q*1.35,Q*1.5]);for(const a of s.u)if(a.p!==s.hq)boxes.push([X(a.p),Y(a.p),P*1.35,P*1.55])}
  if(!Board.tags||!moving&&!(down&&down.slid)){const key=Board.cam.l+JSON.stringify(g.s.map(s=>[s.hq,s.b.map(b=>b.p),s.u.map(u=>u.p)]));if(!Board.tags||Board.key!==key){if(Board.key&&Board.key[0]!==key[0])Board.tags=null;Board.key=key;Board.names(c,boxes)}}
  if(sel||links)Board.drawNames(c);                                                 // names sit under the choices while you choose
  if(links)for(const[p,k]of links.lines){c.lineCap='round';for(const[w,col]of[[u*.75,DARK],[u*.38,GANG[k].l]]){c.lineWidth=w;c.strokeStyle=col;c.beginPath();c.moveTo(X(p),Y(p));c.lineTo(X(links.p),Y(links.p));c.stroke()}}
  for(const s of S)if(s.id===undefined){const good=tips&&M.ground[s.p]===want,r=(good?4.6:3)*d;c.fillStyle=DARK;c.beginPath();c.arc(X(s.p),Y(s.p),r+1.6*d,0,7);c.fill();c.fillStyle='#fff';c.beginPath();c.arc(X(s.p),Y(s.p),r,0,7);c.fill();if(good){c.fillStyle=DARK;c.beginPath();c.arc(X(s.p),Y(s.p),r*.45,0,7);c.fill()}}
  const ring=(x,y,r,w=2)=>{c.lineWidth=(w+2)*d;c.strokeStyle=DARK;c.strokeRect(x-r,y-r,2*r,2*r);c.lineWidth=w*d;c.strokeStyle='#fff';c.strokeRect(x-r,y-r,2*r,2*r)};
  g.s.forEach((s,k)=>{for(const b of s.b){const off=g.ow[M.hood[b.p]]!==k,x=X(b.p),y=Y(b.p);stamp(c,sprite(`b${b.t}${k}${b.l}${off}`,Q,(g,x,y,s)=>square(g,x,y,s,k,b.l,MARK[b.t],off)),x,y);hits.push({k:'bld',side:k,o:b,x:x/d,y:y/d})}
    const x=X(s.hq),y=Y(s.hq);stamp(c,sprite('hq'+k,u*1.9,(g,x,y,s)=>square(g,x,y,s,k,1,hqMark)),x,y);hits.push({k:'hq',side:k,x:x/d,y:y/d});
    const at=s.u.filter(a=>a.p===s.hq&&!anim.some(q=>q.id===a.id)),n=at.filter(a=>!a.o).length,o=at.length-n;c.font=Math.max(9*d,u*1.3)+'px Silkscreen';c.textAlign='center';c.textBaseline='middle';
    [[n,'#fff',DARK,-1],[o,DARK,'#fff',1]].forEach(([v,bg,fg,side])=>{if(!v)return;const r=Math.max(7*d,u),bx=x+side*u*1.9,by=y+u*2;c.fillStyle=DARK;c.fillRect(bx-r-d,by-r-d,2*r+2*d,2*r+2*d);c.fillStyle=bg;c.fillRect(bx-r,by-r,2*r,2*r);if(bg===DARK){c.strokeStyle='#fff';c.lineWidth=d;c.strokeRect(bx-r,by-r,2*r,2*r)}c.fillStyle=fg;c.fillText(v,bx+d*.5,by)});
    for(const a of s.u){const mov=anim.some(q=>q.id===a.id);if(a.p===s.hq&&!mov)continue;const[x,y]=pos(a);stamp(c,sprite(`u${a.t}${k}${a.l}`,P,(g,x,y,s)=>fighter(g,x,y,s,a.t,k,a.l)),x,y);
      const st=Math.min(5,a.st);if(st&&!mov){const w=P*.42,y2=y+P*(a.l>1?1.85:1.5);c.fillStyle=DARK;c.fillRect(x-w*2.5-d,y2-d,w*5+2*d,P*.22+2*d);c.fillStyle='#fff';c.fillRect(x-w*2.5,y2,w*st,P*.22)}
      if(a.p!==s.hq)hits.push({k:'unit',side:k,o:a,x:x/d,y:y/d})}});
  if(!(sel||links))Board.drawNames(c);
  for(const s of S)if(s.id!==undefined)ring(X(s.p),Y(s.p),s.p===g.s[YOU].hq?u*2.7:P*1.75);
  if(sel&&sel.unit!==undefined){const a=R.by(g,YOU,sel.unit);if(a){ring(X(a.p),Y(a.p),a.p===g.s[YOU].hq?u*2.7:P*1.75,3);if(g.mv&&mine())for(const b of R.targets(g,YOU))if(R.reaches(g,YOU,a,b.p)){const r=b.hq?u*2.8:P*1.9;c.setLineDash([4*d,3*d]);c.lineWidth=2*d;c.strokeStyle='#fff';c.beginPath();c.arc(X(b.p),Y(b.p),r,0,7);c.stroke();c.setLineDash([])}}}
  if(sel&&sel.target)ring(X(sel.target.p),Y(sel.target.p),sel.target.hq?u*2.7:P*1.75,3);
  for(const p of marks)if(!sel){c.lineWidth=2*d;c.strokeStyle='#fff';c.beginPath();c.arc(X(p),Y(p),P*2,0,7);c.stroke()}
  if(aim){const x=X(aim.p),y=Y(aim.p);c.lineWidth=3*d;c.strokeStyle='#fff';c.beginPath();c.arc(x,y,P*2,0,7);c.stroke();if(aim.id===undefined)ghost(c,x,y,P,.95)}
  if(down&&down.moved&&!aim&&down.gx!==undefined)ghost(c,down.gx*d,down.gy*d,P,.6);
  if(flash){const f=(t0-flash.t0)/650;if(f<1){more=true;const x=X(flash.p),y=Y(flash.p);if(f>0){c.save();c.translate(x,y);c.globalAlpha=1-f*f;c.fillStyle='#fff';star(c,u*(2+f*5));c.restore()}}else flash=null}
  if(more)draw();
}
function ghost(c,x,y,s,a){const t=sel&&(sel.card!==undefined?g.s[YOU].hand[sel.card]:sel.unit!==undefined?R.by(g,YOU,sel.unit).t:null);if(t===null||t===undefined||t===false||t>8)return;c.save();c.globalAlpha=a;if(t<6)fighter(c,x,y,s,t,YOU);else square(c,x,y,s,YOU,1,MARK[t-6]);c.restore()}

// ---- rules and settings
function openRules(){
  const Z=$('rules');Z.hidden=false;Z.replaceChildren();const row=el('div','row'),b=(t,cls,f)=>{const q=el('button','go '+cls,t);q.onclick=f;row.append(q);return q};
  b('Back to the game','',()=>{Z.hidden=true});const tb=b(`Tips: ${tips?'on':'off'}`,'alt',()=>{tips=!tips;store.set(SAVE+'-tips',tips?1:'');tb.textContent=`Tips: ${tips?'on':'off'}`;draw()});
  b('New game','alt',chooser);Z.append(row);
  const H=(t,...p)=>{Z.append(el('h2','',t));p.forEach(x=>Z.append(el('p','',x)))};
  H('Win',`Hold ${M.need} of ${M.H} hoods, win a battle at the rival’s HQ, or win the final War after turn ${R.TURNS}.`);
  H('Your turn',`Choose ${R.PLAYS} of ${R.OFFER} free cards. Play ${R.PLAYS} cards and make ${R.MOVES} moves or attacks, in any order.`,'Pinch, double tap or scroll to zoom. Drag the map to pan.','Fighters go in your own hoods, or claim an empty one next door. Up to 4 a hood. They move through your own turf only.','Undo works until you attack or end your turn.');
  H('Fighters');const T=el('table'),h=el('tr');['','','HP','Attack','Speed','Hoods a move','Likes (+25%)','In a fight'].forEach(x=>h.append(el('th','',x)));T.append(h);
  R.UNITS.forEach((q,i)=>{const r=el('tr'),c=el('td');c.append(cardPic(i));r.append(c);[q.n,q.hp,q.at,q.sp,q.mv,LIKES[q.likes],q.does].forEach(x=>r.append(el('td','',x)));T.append(r)});Z.append(T);
  H('Cards','Fighter on the same fighter: +1 level, worth +60% HP and Attack. White squares show the level.','Buildings: +10% a level to your fighters in that hood and next door. They never move.','Enhancements stay on one fighter for good.');
  H('Battles','Tap a rival piece, then Attack. Everyone who can get there in about 4 seconds joins, on both sides. Faster fighters and main roads reach further.','Attackers lose 10% HP on the way in. A fighter that stays put digs in: +20% HP and Attack a turn, up to double, while defending its own hood. The white line under it shows how much.','Losers go back to HQ and miss 2 turns. If nobody is left in the hood, the attacker takes it. Each battle won gives +5%.','The first side to win a battle takes a card of one of the other side’s fighters.');
  H('The final War','Both sides meet in one battle. Fighters still out after a loss miss it. Each hood and each level adds 2%. Digging in doesn’t count.');Z.scrollTop=0;
}
$('menu').onclick=openRules;
// ---- choosing a district
let DIST=[];
function chooser(){const Z=$('rules');Z.hidden=false;Z.replaceChildren();if(g){const row=el('div','row'),q=el('button','go','Back to the game');q.onclick=()=>{Z.hidden=true};row.append(q);Z.append(row)}
  Z.append(el('h1','','Coldblock'),el('p','',g&&g.phase!=='over'?'Choose a district. The game you are in will be lost.':'Choose a district.'));
  let c='',G;for(const d of DIST){if(d.city!==c){c=d.city;G=el('div','dist');Z.append(el('h2','',c),G)}const q=el('button','',d.name);q.append(el('small','',`${d.hoods} hoods`));q.onclick=async()=>{q.textContent='Loading';try{await open(d.id);Z.hidden=true;newGame()}catch{q.textContent='Could not load. Tap to try again.'}};G.append(q)}
  const a=el('p'),l=el('a','','OpenStreetMap contributors');l.href='https://www.openstreetmap.org/copyright';l.target='_blank';l.rel='noopener';a.append('Map data © ',l,'. Shop names are fictional.');Z.append(a);Z.scrollTop=0}
async function open(id){const img=new Image();img.src=`boards/${id}.webp`;const[b]=await Promise.all([fetch(`boards/${id}.json`).then(r=>{if(!r.ok)throw 0;return r.json()}),img.decode()]);M=R.setBoard(b);Board.load(b,img);$('c').setAttribute('aria-label',b.name+' board')}
$('full').onclick=async()=>{const D=document,E=D.documentElement;
  if(D.fullscreenElement||D.webkitFullscreenElement)return(D.exitFullscreen||D.webkitExitFullscreen).call(D);
  try{const f=E.requestFullscreen||E.webkitRequestFullscreen;if(!f)throw 0;await f.call(E,{navigationUI:'hide'});try{await screen.orientation.lock('landscape')}catch{}}
  catch{$('note').textContent='Full screen is blocked here'}};
addEventListener('keydown',e=>{if(e.key==='Escape')$('rules').hidden=true});

(async()=>{
  [DIST]=await Promise.all([fetch('boards/index.json').then(r=>r.json()),document.fonts.load('12px Silkscreen')]);tips=!!store.get(SAVE+'-tips');
  if(matchMedia('(display-mode: fullscreen)').matches)$('full').hidden=true;      // the installed app is full screen already
  addEventListener('resize',()=>{if(Board.b){Board.size();draw()}});
  try{g=JSON.parse(store.get(SAVE));if(!g||g.v!==2||!DIST.some(d=>d.id===g.board))g=null;else{await open(g.board);if(g.ow.length!==M.H)g=null}}catch{g=null}
  if(!g)chooser();else{Board.turf(g.ow);if(g.phase==='rival')rival();else if(g.phase==='over')result();else if(g.phase==='war'){say('The final War',['One battle for the district. Fighters still out miss it.'],{btn:'Start the War',go:finalWar});refresh()}
    else if(g.phase==='draft'){if(g.news)news();else{pickMsg();refresh()}}else{hint();refresh()}}
})();
}
