// Independently validate the CSV's flattening ranks and Lie action ranks modulo 59.
// Node.js, no third-party packages. This does not regenerate the rational arrays.
const fs=require("fs"), path=require("path");
const p=59; const mod=x=>((x%p)+p)%p;
function inv(x){for(let y=1;y<p;y++)if(mod(x*y)===1)return y;throw Error("bad denominator")}
function rank(rows){const piv=new Map();for(const row of rows){const a=row.map(mod);for(let j=0;j<a.length;j++){if(!a[j])continue;if(!piv.has(j)){const u=inv(a[j]);piv.set(j,a.map(v=>mod(v*u)));break;}const b=piv.get(j),s=a[j];for(let k=j;k<a.length;k++)a[k]=mod(a[k]-s*b[k]);}}return piv.size}
const lines=fs.readFileSync(path.join(__dirname,"Swap-Arrays.csv"),"utf8").trim().split(/\n/);
if(lines.shift()!=="format,tensor,i,j,k,coefficient") throw Error("header");
const entries=lines.map(x=>{const[f,t,i,j,k,c]=x.split(",");const [a,b=1]=c.split("/").map(Number);return {f,t,pos:[+i,+j,+k],v:mod(a*inv(b))}});
if(entries.length!==286) throw Error("count");
for(const f of ["588","777"])for(const t of ["1","2"]){
 const d=Array.from(f).map(Number),e=entries.filter(x=>x.f===f&&x.t===t),n=d.reduce((a,b)=>a*b,1),col=d.reduce((s,x)=>s+x*x,0),rows=Array.from({length:n},()=>Array(col).fill(0)),fid=pos=>pos.reduce((s,x,j)=>s*d[j]+x,0);
 const flats=d.map(x=>Array.from({length:x},()=>Array(n/x).fill(0)));let unique=new Set();
 for(const {pos,v} of e){if(unique.has(pos.join(",")))throw Error("duplicate");unique.add(pos.join(","));let off=0;for(let j=0;j<3;j++){const idx=pos.reduce((s,x,i)=>i===j?s:s*d[i]+x,0);flats[j][pos[j]][idx]=v;for(let h=0;h<d[j];h++){const q=pos.slice();q[j]=h;rows[fid(q)][off+pos[j]*d[j]+h]=mod(rows[fid(q)][off+pos[j]*d[j]+h]+v)}off+=d[j]*d[j]}}
 const r=rank(rows), rr=flats.map(rank);
 if(rr.join()!==d.join()||col-r!==5)throw Error("rank mismatch");
 console.log(f,t,e.length,rr.join(","),r,col-r);
}
