# GAP 4.14.0 with SmallGrp, PrimGrp and TransGrp.
# From this folder: gap -A -r -q -b -T trace_eight.g
# Enumerate the eight-letter gcd-one exceptions up to relabelling.
for package in ["smallgrp","primgrp","transgrp"] do
    if LoadPackage(package)<>true then Error("missing package ",package); fi;
od;
SizeScreen([120,24]);;

# In the orientation of the proof the first action contains a subgroup
# acting regularly on six letters and fixing the remaining two.
ContainsSixOrbit := function(U)
    local a,b,R,T;
    if Size(U) mod 6<>0 then return false; fi;
    R:=Filtered(Elements(U), x->CycleStructurePerm(x)=[,2]);
    T:=Filtered(Elements(U), x->CycleStructurePerm(x)=[3]);
    for a in R do
        for b in T do
            if a^b=a^-1 and Length(Orbit(Group(a,b),MovedPoints(a)[1]))=6 then
                return true;
            fi;
        od;
    od;
    return false;
end;

ClassifySecondActions := function(G)
    local sub,eligible,tests,mark,components,targets,orders,search,hits;
    sub:=List(ConjugacyClassesSubgroups(G),Representative);
    eligible:=Filtered(sub,U->Index(G,U)<=8);
    tests:=Filtered(sub,T->Size(T)=1 or IsPrimePowerInt(Size(T)));
    # Number of right cosets of U fixed by T.
    mark:=function(U,T)
        return Number(RightCosets(G,U),p->IsSubgroup(U^Representative(p),T));
    end;
    components:=List(eligible,U->List(tests,T->mark(U,T)));
    targets:=List(tests,T->8-Length(MovedPoints(T)));
    orders:=List(eligible,U->Index(G,U));
    hits:=[];
    # Enumerate multisets of transitive orbits with equal prime-power marks.
    search:=function(first,r,vec,summands)
        local j,rem,ds,marks,missing,minima;
        if r=0 then
            if not IsZero(vec) then return; fi;
            marks:=List(sub,T->8-Length(MovedPoints(T))-Sum(summands,V->mark(V,T)));
            if IsZero(marks) then return;fi;
            # H succeeds iff it contains no conjugate of a subgroup
            # whose mark differs. Equivalently, each missing T fixes
            # zero points of the coset space of H.
            missing:=List(Filtered([1..Length(sub)],i->marks[i]<>0),i->sub[i]);
            ds:=Set(List(Filtered(sub,H->ForAll(missing,T->mark(H,T)=0)),H->Index(G,H)));
            minima:=Filtered(ds,d->ForAll(ds,e->e=d or d mod e<>0));
            Add(hits,[IdGroup(G),SortedList(List(Orbits(G,[1..8]),Length)),
                      SortedList(List(summands,U->Index(G,U))),minima]);
            return;
        fi;
        for j in [first..Length(eligible)] do
            if orders[j]<=r then
                rem:=vec-components[j];
                if Minimum(rem)>=0 then
                    search(j,r-orders[j],rem,Concatenation(summands,[eligible[j]]));
                fi;
            fi;
        od;
    end;
    search(1,8,targets,[]);
    return hits;
end;

groups8:=List(ConjugacyClassesSubgroups(SymmetricGroup(8)),Representative);;
eligible8:=Filtered(groups8,ContainsSixOrbit);;
hits8:=SortedList(Concatenation(List(eligible8,ClassifySecondActions)));;
if Length(groups8)<>296 or Length(eligible8)<>27 or hits8<>
    [[[6,1],[1,1,6],[2,3,3],[2,3]],
     [[12,4],[2,6],[2,6],[2,3]],
     [[48,29],[8],[8],[2,3]]] then
    Error("unexpected eight-letter census");
fi;
Print(Length(groups8)," subgroup classes, ",Length(eligible8)," after the regular orbit test\n");
Print("SmallGrp ID, first orbits, second orbits, divisibility minima\n");
for result in hits8 do Print(result,"\n"); od;
Print("Verified all three actions.\n");
QUIT;
