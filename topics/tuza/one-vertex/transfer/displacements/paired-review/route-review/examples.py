"""Input data for the independent routing review. Words list heads before tips."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'retirement-review'))
from hypotheses import Graph, only, word, triangles, rank, side, pairs, add, starter, R, Q, MIX, ring

def words(s):
    return set(map(word,s.split()))

C=('abR ahS ajB bjT acT chV','RS RB TV','RP SQ BK TU VL','')
D=('abR adS akU cbV cdP ckQ acT beT dfT','RS RU PV PQ','RE SJ UK VL PM QN TZ','')
X=('abR ahS acT chV bjT jyU ymL','RS TV UL','RP SQ TU VK LN','bP')
P=('hnK npM','KM','MW','')
E=('abR ahS ajN bjT acT chV jyU ymL hnK npO','RS RN TV UL KO','RP SQ TU VK LW OY NZ','bP')
inputs={
'opposite':(R['opposite'][0],'','abT'),
'two':(R['two opposite'][0],'','abT adM'),
'dirty':(C,'','abT'),
'joint':(D,'','abT cbT'),
'provisional':(add(starter,X),'','abT'),
'permanent':(add(starter,X,P),'','abT'),
'paired permanent':(add(starter,E),'','abT'),
}
B=('abR ahS adP bdT afT fhV cdD chK cbQ cgT ghW brX rsA dtY tuB alA cmB',
   'RS RP TV DK DQ TW XA YB SA KB','RX DY SK PN QO TU VZ WH AC BE','')
A=('anA apB enC epD','AB CD','AC BD','')
Y=('ebH efI egT','HI','HF IG','bF')
Z=('boO bqW roM rqZ','OW MZ','OM WZ','')
ext=('abR ahS acT chV bjT','RS TV','RP SQ VK','bP')
extjoint=('abR ahP cbS ckQ acT ghW gkV akI bfT','RP SQ WV TI','RS PW QV TU','')
mix={
'unexposed reversal':(ext,'','abT'),
'joint external':(extjoint,'',''),
'blocked special':(add(A,X,Y,Z),'bqW','abT ebT'),
}

# Both sources send a reversed request to bT. The two remaining straight
# requests to acT have common incoming d. A provisional step displaces acT.
mix['joint displaced']=(add((*D[:3],'bE bL'),('anA apB cnC cpD','AB CD','AC BD',''),
                              ('erZ rtG','ZG','HG','')),'','abT cbT')
