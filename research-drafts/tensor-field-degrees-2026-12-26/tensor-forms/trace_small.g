# Independent small-size check in GAP 4.14.0.
for package in ["smallgrp","primgrp","transgrp"] do
    if LoadPackage(package)<>true then Error("missing package ",package); fi;
od;
SizeScreen([120,24]);;
CheckSmallTraceActions:=function(n)
    local S,G,cls,H,f,g,ds,small,F,answers,solv,expected;
    S:=SymmetricGroup(n);
    G:=DirectProduct(S,S);
    cls:=ConjugacyClassesSubgroups(G);
    answers:=[];solv:=[];
    f:=Projection(G,1);g:=Projection(G,2);
    for F in cls do
        H:=Representative(F);
        ds:=Set(List(Orbits(H,AsList(S),function(y,h) return Image(f,h)^-1*y*Image(g,h); end),Length));
        small:=Filtered(ds,d->ForAll(ds,m->m=d or d mod m<>0));
        Add(answers,small);
        if IsSolvableGroup(H) then Add(solv,small); fi;
    od;
    expected:=List(DivisorsInt(Factorial(n)),i->[i]);
    if n=5 then Append(expected,[[6,9],[10,25],[12,18],[24,36],[48,72]]); fi;
    if Set(answers)<>Set(expected) or Set(solv)<>Set(expected) or
       Length(cls)<>[1,5,22,274,809][n] then Error("unexpected small census");fi;
    Print(n, " letters, ",Length(cls)," classes, ",Length(expected)," patterns\n");
end;
for n in [2..5] do CheckSmallTraceActions(n);od;
Print("Verified all small patterns and solvable witnesses.\n");
QUIT;
