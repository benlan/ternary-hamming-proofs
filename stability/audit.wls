(* Regenerate both seeds and check all centers by the square of
   the one-letter adjacency operator on a 10-dimensional array. *)
g={2,0,1,2,1,1};
code[k_]:=Module[{G=Table[RotateRight[PadRight[g,k+5],j],{j,0,k-1}]},
  Mod[Tuples[Range[0,2],k].G,3]];
c=code[5]; big=code[6];
p=Select[c,First[#]!=0&]; p11=Select[big,First[#]!=0&];
stage=0;
assert[ok_]:=If[!TrueQ[ok],Print["failed at ",stage];Exit[1]];
stage=1;Print["Seed counts ",{Length[p],Length[p11]}];assert[Length[p]==162 && Length[p11]==486];
stage=2;Do[Print["Weight ",Min[Count[#,Except[0]]&/@Rest[cc]]];assert[DuplicateFreeQ[cc] && Min[Count[#,Except[0]]&/@Rest[cc]]==5],{cc,{c,big}}];
n=10; m=3^9; id[x_]:=1+x . (3^Range[9,0,-1]);
u=Select[Tuples[Range[0,2],9],Count[#,0]>=7&];
A=Join[Complement[Range[m],id[Prepend[#,0]]&/@u], id/@p,{m+1}];
B=Range[2,m+1];
stage=3;Print["Demand size ",{Length[A],Min[A],Max[A]}];assert[Length[A]==m && DuplicateFreeQ[A]];
f=ConstantArray[0,3^10];f[[A]]=1;
adj[v_]:=Module[{t=ArrayReshape[v,ConstantArray[3,n]]},
  Flatten[Total[Table[RotateLeft[t,UnitVector[n,i]]+RotateRight[t,UnitVector[n,i]],{i,n}]]]];
d=adj[f];load=f+d+(adj[d]-d-20f)/2;
outside=load[[Complement[Range[3^10],B]]];
stage=4;Print["Load stats ",{Max[outside],First[load],Total[load]}];assert[Max[outside]==20 && First[load]==1 && Total[load]==201m];
Print["Length-ten seed and length-eleven seed ",{Length[p],Length[p11]}];
Print["exterior loads ",KeySort[Counts[outside]]];
Print["above cap ",Count[load,x_/;x>20]];
Exit[0]
