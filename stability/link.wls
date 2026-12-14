SetDirectory[DirectoryName[ExpandFileName[$InputFileName]]];
paclet=Environment["PILOT_LEANLINK"];
If[StringQ[paclet] && DirectoryQ[paclet],PacletDirectoryLoad[paclet]];
Needs["Wolfram`LeanLink`"];
project=Environment["LEAN_PROJECT"];
If[!StringQ[project],project=FileNameJoin[{Directory[],"bridge"}]];
check[{mod_,name_}]:=Module[{env,term,ax,result,row},
 env=LeanImport["Imports"->{mod},"ProjectDir"->project,"Filter"->name,"LoadExtensions"->False];
 If[Head[env]=!=LeanEnvironment,Print[env];Quit[2]];
 term=env[name];ax=term["Axioms"];result=LeanVerify[term,"TimeLimit"->120];
 row=<|"theorem"->name,"strictVerified"->MatchQ[result,_Success],"axioms"->ax|>;
 Print[row];LeanFreeEnvironment[env];row];
targets={{"Packing","Ten.spec"},{"Edits","Ten.aSize"},{"Edits","Ten.bSize"},
 {"StabilityTen","Ten.exterior"},{"StabilityTen","Ten.noFace"},
 {"StabilityTen","Ten.counterexample"},{"StabilityNine","Nine.stabilityNine"},
 {"Boundary","Boundary.sixThroughTen"},
 {"Seed","Family.checked"},{"Supplies","Family.exactSupply"},
 {"GeneralLoad","Family.exterior"},{"Threshold","Boundary.threshold"}};
rows=check /@ targets;
Export["leanlink.json",<|"Wolfram"->$Version,"LeanLink"->PacletObject["Wolfram/LeanLink"]["Version"],"results"->rows|>,"RawJSON"];
Quit[If[And@@Lookup[rows,"strictVerified"] && FreeQ[rows,"sorryAx"],0,1]];
