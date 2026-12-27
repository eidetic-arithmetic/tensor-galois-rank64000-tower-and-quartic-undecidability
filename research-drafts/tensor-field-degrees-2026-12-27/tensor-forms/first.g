# Optional independent check. Run gap -q first.g
a:=(1,2,3,4,5,6,7,8);;
b:=(9,10);;
c:=(9,11,13,15,17)(10,12,14,16,18);;
G:=Group(a,b,c);;
C:=ConjugacyClassesSubgroups(G);;
Print("classes ",Length(C)," subgroups ",Sum(C,Size)," eligible ",Sum(Filtered(C,c->Gcd(List(Orbits(Representative(c),[1..18]),Length))=1),Size),"\n");
QUIT;
