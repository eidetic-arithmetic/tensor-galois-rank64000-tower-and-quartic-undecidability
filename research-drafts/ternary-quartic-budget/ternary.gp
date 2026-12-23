\\ A degree-four ray in a cone. All equations and solutions in dossiers/ternary-budget.md.
\\ PARI/GP 2.17.2. Use the nonzero certification flag for the Thue initialization.
F(a,b,c) = (b^2-a*c)^2 + (c^2-2*a^2)^2;
T = thueinit(x^4-2, 1);
pos = Set(thue(T,1));
neg = Set(thue(T,-1));
if(pos != Set([[-1,0],[1,0]]), error("positive level"));
if(neg != Set([[-1,-1],[-1,1],[1,-1],[1,1]]), error("negative level"));
triples = Set(concat(pos, neg));
recover(v) = [v[2]^2,v[1]*v[2],v[1]^2];
inside(w) = w[1]>0 && w[1]<=w[2] && w[2]<=2*w[1] && w[1]<=w[3] && w[3]<=2*w[1];
hits = Set(select(inside,apply(recover,triples)));
if(hits != [[1,1,1]] || F(1,1,1) != 1, error("cone"));
print("Quartic Thue levels ",pos," and ",neg,". Nonzero cone hits ",hits);
