\\ Optional PARI/GP search in §3 of Tensor-Norms. Tested with GP 2.17.2.
\\ Run gp -q -f find_norm_six.gp. This step can take many minutes.
\\ For verification of the supplied answer use check_norm_cubes.py instead.
\\ The generator and units selected in a fresh run need not be identical.
default(parisizemax,2400000000);
default(parisize,128000000);
default(realprecision,72);
default(nbthreads,2);
kz=polcompositum(y^4+1,y^2-y-1,3);
f=polcompositum(kz[1],y^3-3*y+1,3);
P=f[1]; z=subst(lift(kz[2]),y,f[2]); w=subst(lift(kz[3]),y,f[2]); t=f[3];
u=1+2*t; a=1+z+w*z^2;
r=(w-1)*(z+z^4+(t^2-2)*z^2); v=(2-t-t^2)*z^7+w-1;
cc=(r^2-u*z*v^2)/a;
if(norm(cc)!=802379430001,error("wrong absolute norm"));
print("Computing number field data in degrees 24 and 48.");
b=rnfisnorminit(P,x^2-z,1);
Z=b[2]; F=b[1]; R=Z.pol; j=Mod(x,x^2-z); yy=Mod(y,P);

\\ Express the absolute primitive element in the relative basis.
vv(q)=Colrev(Vec(lift(q)),24);
tv(q)=concat(vv(polcoef(lift(q),0,x)),vv(polcoef(lift(q),1,x)));
genabs=j+b[4][3]*yy;
if(subst(R,x,genabs)!=0,error("absolute generator"));
BB=matconcat(vector(48,i,tv(genabs^(i-1))));
B0=BB^(-1);
toabs(q)=Mod(Polrev(B0*tv(q),x),R);
torel(q)={my(s=BB*Colrev(Vec(lift(q)),48));Mod(Polrev(s[1..24],y),P)+j*Mod(Polrev(s[25..48],y),P)};
ct=toabs(cc); rho=toabs(-j+b[4][3]*yy);
if(torel(ct)!=cc || nfgaloisapply(Z,rho,toabs(j))!=-toabs(j),error("basis transport"));

\\ Choose one prime and adjust its class without changing its ideal norm.
fct=idealfactor(Z,ct);
if(fct[,2]!=[1,1]~ || Z.no%2==0,error("expected a split prime and odd order"));
A=fct[1,1];
J=idealpow(Z,A,(Z.no+1)/2,1);
D=idealdiv(Z,idealmul(Z,A,nfgaloisapply(Z,rho,J)),J);
w0=bnfisprincipal(Z,D,3);
if(vecmax(abs(w0[1]))!=0,error("ideal not principal"));
q=torel(nfbasistoalg(Z,w0[2]));
e=bnfisunit(F,cc/norm(q));
gen=concat(Z.fu,[Z.tu[2]]);
fn=concat(F.fu,[F.tu[2]]);
us=matconcat(vector(#gen,i,bnfisunit(F,norm(torel(gen[i])))));
print("Class number returned ", Z.no, ", unit norm rank mod 2 ", matrank(Mod(us,2)));
bvec=lift(matinverseimage(Mod(us,2),Mod(e,2)));
avec=(e-us*bvec)/2;
res=q*prod(i=1,#gen,torel(gen[i])^bvec[i])*prod(i=1,#fn,fn[i]^avec[i]);
if(norm(res)!=cc,error("relative norm check failed"));
bb=r/res; bb1=j*v/res;
if(norm(bb)+u*norm(bb1)!=a || norm(bb+bb1)!=norm(bb)+norm(bb1),error("final norm"));
print("Exact norm verified.");

\\ Convert from the t basis, then from t=(s^2-1)/2 to powers of s.
M=matrix(24,24,i,k,polcoef(lift(t^((k-1)\8)*w^(((k-1)\4)%2)*z^((k-1)%4)),i-1,y));
coord(q)=M^(-1)*Colrev(Vec(lift(q)),24);
B=[bb,bb1];
globalm=matrix(6,6,i,k,polcoef(((x^2-1)/2)^((k-1)%3)*x^((k-1)\3),i-1));
Mv=matrix(6,16);
for(ii=1,2,for(a0=0,1,co=coord(polcoef(lift(B[ii]),a0,x));for(k=0,2,for(l=1,8,Mv[k+3*(ii-1)+1,l+8*a0]=co[k*8+l]))));
M2=globalm*Mv;
den=denominator(M2);
print("Denominator ",den);
for(i=1,6,print(M2[i,]*den));
quit;
