import fs from'node:fs';
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output',fl=Math.floor;
const[V,NA,NU,RF,DV,CI,NM]=['#VALUE!','#N/A','#NUM!','#REF!','#DIV/0!','#CIRC!','#NAME?'].map(e=>({e})),er=v=>v&&v.e,fin=x=>isFinite(x)?x:NU;
const NT=/^\s*([+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?)\s*(%?)\s*$/;
const toN=v=>typeof v=='number'?v:v==null?0:er(v)?v:typeof v=='boolean'?v?1:0:(m=>m?+m[1]/(m[2]?100:1):V)(NT.exec(v));
const toT=v=>typeof v=='string'?v:v==null?'':er(v)?v:typeof v=='boolean'?v?'TRUE':'FALSE':''+(+v.toPrecision(15));
const toB=v=>typeof v=='boolean'?v:er(v)?v:v==null?false:typeof v=='number'?v!==0:({TRUE:true,FALSE:false}[v.toUpperCase()]??V);
const rk=v=>typeof v=='number'?0:typeof v=='string'?1:2;
const ord=(a,b)=>{a=a??[0,'',false][rk(b)];b=b??[0,'',false][rk(a)];const x=rk(a),y=rk(b);if(x!=y)return x<y?-1:1;if(x==1)a=a.toLowerCase(),b=b.toLowerCase();return a<b?-1:a>b?1:0};
const DFC=(y,m,d)=>{y-=m<=2?1:0;const e=fl(y/400),o=y-e*400;return e*146097+o*365+fl(o/4)-fl(o/100)+fl((153*(m+(m>2?-3:9))+2)/5)+d-1-719468};
const CFD=z=>{z+=719468;const e=fl(z/146097),o=z-e*146097,y=fl((o-fl(o/1460)+fl(o/36524)-fl(o/146096))/365),p=o-(365*y+fl(y/4)-fl(y/100)),s=fl((5*p+2)/153),d=p-fl((153*s+2)/5)+1,m=s+(s<10?3:-9);return[y+e*400+(m<=2?1:0),m,d]};
const EP=DFC(1899,12,30),cc=s=>[s.charCodeAt()-64,+s.slice(1)];
const TR=/\s*(?:(\d+(?:\.\d+)?)|("(?:[^"]|"")*")|(\$?[A-Z]\$?[1-9]\d{0,2}(?::\$?[A-Z]\$?[1-9]\d{0,2})?)(?![A-Za-z0-9_.(])|([A-Za-z_][A-Za-z0-9_.]*)|(<>|<=|>=|[-+*/^&=<>%(),]))/y;
function P(src){const ts=[];let m;TR.lastIndex=0;while(TR.lastIndex<src.length&&(m=TR.exec(src)))ts.push(m);let i=0;const op=v=>ts[i]?.[5]==v;
const pr=()=>{const t=ts[i++];if(t[1])return+t[1];if(t[2])return t[2].slice(1,-1).replaceAll('""','"');if(t[3]){const p=t[3].replaceAll('$','').split(':').map(cc),a=p[0],b=p[1]||a;return p[1]?['g',Math.min(a[0],b[0]),Math.min(a[1],b[1]),Math.max(a[0],b[0]),Math.max(a[1],b[1])]:['r',a[0],a[1]]}if(t[4]){const w=t[4].toUpperCase();if(op('(')){const A=[];for(i++;!op(')');A.push(ex(0)))if(op(','))i++;i++;return['f',w,A]}if(w=='TRUE'||w=='FALSE')return w=='TRUE';return['n',w]}if(t[5]=='('){const e=ex(0);i++;return e}};
const pc=()=>{let a=op('-')||op('+')?['u',ts[i++][5],pc()]:pr();while(op('%')){i++;a=['p',a]}return a};
const LV=[['=','<>','<','>','<=','>='],['&'],['+','-'],['*','/'],['^'],[]],ex=d=>{let a=d>4?pc():ex(d+1);while(LV[d].includes(ts[i]?.[5]))a=['b',ts[i++][5],a,ex(d+1)];return a};
return ex(0)}
const cn=s=>s[0]=="'"?s.slice(1):s=='TRUE'?true:s=='FALSE'?false:/^-?\d+(\.\d+)?$/.test(s)?+s:s;
const fmt=v=>er(v)?v.e:typeof v=='boolean'?v?'TRUE':'FALSE':typeof v=='string'?JSON.stringify(v):''+v;
const ac=(A,a,b)=>A.length<a||A.length>(b??a);
function solve(text){
const at=new Map();
for(const ln of text.split('\n'))if(ln){const p=ln.split('\t'),t=p[1],c=p[0].charCodeAt()-64,r=+p[0].slice(1),f=t[0]=='=';at.set(r*32+c,{ref:p[0],c,r,t,f,a:f?P(t.slice(1)):null,v:f?undefined:cn(t)})}
const Fs=[...at.values()].filter(x=>x.f);
const nm=(n,S,R)=>{if(typeof n!='object')return;if(n[0]=='r')S.push(n);else if(n[0]=='g')R.push(n);else n.forEach(c=>nm(c,S,R))};
const d2=y=>{const S=[],R=[];nm(y.a,S,R);const o=[];for(const s of S){const g=at.get(s[2]*32+s[1]);if(g&&g.f)o.push(g)}for(const q of R)for(const g of Fs)if(g.c>=q[1]&&g.c<=q[3]&&g.r>=q[2]&&g.r<=q[4])o.push(g);return o};
const circ=new Set();
for(const x of Fs){const sn=[x],q=[x];let c=0;while(q.length&&!c){const y=q.pop();for(const w of d2(y))if(w===x)c=1;else if(!sn.includes(w))sn.push(w),q.push(w)}if(c)circ.add(x)}
const rc=n=>typeof n!='object'?null:n[0]=='g'?n:n[0]=='r'?['g',n[1],n[2],n[1],n[2]]:null;
const co=q=>{const o=[];for(let r=q[2];r<=q[4];r++)for(let c=q[1];c<=q[3];c++)o.push(cv(c,r));return o};
const wh=v=>er(v)?v:Math.trunc(v);
const nu=A=>{const o=[];for(const a of A){const q=rc(a);if(q){for(const v of co(q)){if(er(v))return v;if(typeof v=='number')o.push(v)}}else{const v=toN(ev(a));if(er(v))return v;o.push(v)}}return o};
const lk=(v,L2,t)=>{let f=-1;for(let k=0;k<L2.length;k++){const x=L2[k];if(x===null||er(x)||rk(x)!=rk(v))continue;const o=ord(x,v);if(t==0){if(o==0)return k}else if(t==1?o<=0:o>=0)f=k;else break}return f};
const ag=(A,d)=>{const x=nu(A);if(er(x))return x;if(d&&!x.length)return DV;let s=0;for(const v of x)s+=v;return d?fin(s/x.length):fin(s)};
const mm=(A,f)=>{const x=nu(A);if(er(x))return x;let m=x.length?x[0]:0;for(const v of x)m=f(m,v);return m};
function bi(o,a,b){if(o=='&'){const s=toT(a);if(er(s))return s;const t=toT(b);return er(t)?t:s+t}if(o[0]=='='||o[0]=='<'||o[0]=='>'){if(er(a))return a;if(er(b))return b;const c=ord(a,b);return{'=':c==0,'<>':c!=0,'<':c<0,'>':c>0,'<=':c<=0,'>=':c>=0}[o]}const x=toN(a);if(er(x))return x;const y=toN(b);if(er(y))return y;if(o=='+'||o=='-'||o=='*')return fin(o=='+'?x+y:o=='-'?x-y:x*y);if(o=='/')return y==0?DV:fin(x/y);if(x==0&&y==0)return NU;if(x==0&&y<0)return DV;const p=x**y;return p!=p?NU:fin(p)}
function side(A,l){if(ac(A,1,2))return V;const t=toT(ev(A[0]));if(er(t))return t;const n=A.length==2?g2(A[1]):1;if(er(n))return n;if(n<0)return V;return l?t.slice(0,n):n==0?'':t.slice(-n)}
function part(A,k){if(ac(A,1))return V;let n=toN(ev(A[0]));if(er(n))return n;n=fl(n);return n<61||n>2958465?NU:CFD(n+EP)[k]}
const g2=a=>wh(toN(ev(a)));
const F={
SUM:A=>ag(A),AVERAGE:A=>ag(A,1),MIN:A=>mm(A,(a,b)=>a<b?a:b),MAX:A=>mm(A,(a,b)=>a>b?a:b),
COUNT:A=>{let n=0;for(const a of A){const q=rc(a);if(q){for(const v of co(q))if(typeof v=='number')n++;continue}const v=ev(a);if(typeof v=='number')n++;else if(typeof v=='boolean'||typeof v=='string'&&!er(toN(v)))n++}return n},
IF:A=>{if(ac(A,2,3))return V;const c=toB(ev(A[0]));if(er(c))return c;return c?ev(A[1]):A.length==3?ev(A[2]):false},
VLOOKUP:A=>{if(ac(A,3,4))return V;const v=ev(A[0]);if(er(v))return v;if(v===null)return NA;const q=rc(A[1]);if(!q)return V;const col=g2(A[2]);if(er(col))return col;const ap=A.length==4?toB(ev(A[3])):true;if(er(ap))return ap;if(col<1)return V;if(col>q[3]-q[1]+1)return RF;const k=lk(v,co(['g',q[1],q[2],q[1],q[4]]),ap?1:0);return k<0?NA:cv(q[1]+col-1,q[2]+k)},
INDEX:A=>{if(ac(A,2,3))return V;const q=rc(A[0]);if(!q)return V;let r=g2(A[1]);if(er(r))return r;let c=1;if(A.length==3){c=g2(A[2]);if(er(c))return c}else if(q[2]==q[4]&&q[3]>q[1]){c=r;r=1}if(r<1||c<1)return V;if(r>q[4]-q[2]+1||c>q[3]-q[1]+1)return RF;return cv(q[1]+c-1,q[2]+r-1)},
MATCH:A=>{if(ac(A,2,3))return V;const v=ev(A[0]);if(er(v))return v;if(v===null)return NA;const q=rc(A[1]);if(!q)return V;let t=1;if(A.length==3){t=g2(A[2]);if(er(t))return t;t=Math.sign(t)}if(q[2]!=q[4]&&q[1]!=q[3])return NA;const k=lk(v,co(q),t);return k<0?NA:k+1},
CONCAT:A=>{let s='';for(const a of A){const q=rc(a);for(const v of q?co(q):[ev(a)]){const t=toT(v);if(er(t))return t;s+=t}}return s},
LEFT:A=>side(A,1),RIGHT:A=>side(A,0),
LEN:A=>{if(ac(A,1))return V;const t=toT(ev(A[0]));return er(t)?t:t.length},
DATE:A=>{if(ac(A,3))return V;const p=A.map(g2);for(const x of p)if(er(x))return x;if(p[0]<1900||p[0]>9999)return NU;const mo=p[0]*12+p[1]-1,yy=fl(mo/12),s=DFC(yy,mo-yy*12+1,1)+p[2]-1-EP;return s<61||s>2958465?NU:s},
YEAR:A=>part(A,0),MONTH:A=>part(A,1),DAY:A=>part(A,2)};
function ev(n){if(typeof n!='object')return n;const k=n[0];if(k=='r')return cv(n[1],n[2]);if(k=='g')return V;if(k=='n')return NM;if(k=='u'){const v=ev(n[2]);if(n[1]=='+')return v;const x=toN(v);return er(x)?x:-x||0}if(k=='p'){const x=toN(ev(n[1]));return er(x)?x:x/100}if(k=='f'){const f=F[n[1]];return f?f(n[2]):NM}return bi(n[1],ev(n[2]),ev(n[3]))}
const cv=(c,r)=>{const x=at.get(r*32+c);if(!x)return null;if(!x.f)return x.v;if(circ.has(x))return CI;if(x.v===undefined)x.v=ev(x.a)??0;return x.v};
return Fs.map(x=>x.ref+'\t'+fmt(cv(x.c,x.r))+'\n').join('')}
for(const id of fs.readdirSync(I)){const o=O+'/'+id;fs.mkdirSync(o,{recursive:!0});fs.writeFileSync(o+'/values.txt',solve(fs.readFileSync(I+'/'+id+'/workbook.txt','utf8')))}
