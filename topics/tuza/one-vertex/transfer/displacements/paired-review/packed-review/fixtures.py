from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"joint-review"))
from enumerate_orders import fixture as old, add, parse, rank, triangles
first = ("abR ahP bcS ckQ acT ghW gkV ayU yzJ bfT","RP SQ WV UJ","RS PW QV TU JF","")
provided={
 "idle":first,
 "active opposite":add(first,("fsK","TK","KL","")),
 "active incoming":add(first,("bsK","TK","KL","")),
 "promote":add(first,("fsK sdL dmM","TK LM","KL MN","")),
 "release":("abR ajV adP ahQ ckP cbQ acT alA amB olC omD cyU yzI diT bfT",
            "RV PQ AB CD UI","RZ VW PX QY TU AC BD IF","dX bZ")
}
test = {
 "double":add((*old["two-dual"][:3],""),("bfT ksU","","","")),
 "compete":add((*old["compete-live"][:3],"bZ"),("bfT bpL","","","")),
 "shared":add((old["compete-live"][0].replace("ayU","cyU").replace("drM","crM"),*old["compete-live"][1:3],"bZ"),("bfT bpL","","","")),
 "two wait":add(first,("dlA dmB elC enD deE pmG pnH dqI qrK lfE","AB CD GH IK TE","AC BG DH EI KM","")),
 "plus ordinary":add(first,("imB inC jmD jnE idG mfG dwH wpI","BC DE HI TG","BD CE GH IX","")),
}
test["bridge"] = add(test["double"],("ckG cpH","GH","GV HW","kV"))
boundary = ("abR ahS akP cbD ckE bhT acT hfW fgX","RS RP DE WX","RD SW PE XY","")
