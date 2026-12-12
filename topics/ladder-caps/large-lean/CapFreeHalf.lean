import CapEndpointChecks
import CapFreeGrowth
noncomputable section
open CapFreeGrowth
namespace CapRationalEndpoint
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

private theorem vec0 (a b c d : ℝ) : ![a,b,c,d] (0 : Fin 4) = a := rfl
private theorem vec1 (a b c d : ℝ) : ![a,b,c,d] (1 : Fin 4) = b := rfl
private theorem vec2 (a b c d : ℝ) : ![a,b,c,d] (2 : Fin 4) = c := rfl
private theorem vec3 (a b c d : ℝ) : ![a,b,c,d] (3 : Fin 4) = d := rfl
private theorem row_0 : weights (Free.row 0) (1/2) = ![1, (1/2), (1/4), (1/2)] := by
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, weights, Free.row]
private theorem row_1 : weights (Free.row 1) (1/2) = ![(17/4), 3, (17/8), (15/4)] := by
  rw [weights_succ, row_0]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_2 : weights (Free.row 2) (1/2) = ![(219/8), 20, (117/8), 25] := by
  rw [weights_succ, row_1]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_3 : weights (Free.row 3) (1/2) = ![182, (2133/16), (3127/32), (2659/16)] := by
  rw [weights_succ, row_2]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_4 : weights (Free.row 4) (1/2) = ![(38755/32), (3549/4), (41629/64), (35375/32)] := by
  rw [weights_succ, row_3]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_5 : weights (Free.row 5) (1/2) = ![(515707/64), (188905/32), (138489/32), (235349/32)] := by
  rw [weights_succ, row_4]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_6 : weights (Free.row 6) (1/2) = ![(3431097/64), (5027281/128), (7371141/256), (6263229/128)] := by
  rw [weights_succ, row_5]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_7 : weights (Free.row 7) (1/2) = ![(91310485/256), (8361819/32), (98082661/512), (83340379/256)] := by
  rw [weights_succ, row_6]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_8 : weights (Free.row 8) (1/2) = ![(1215004871/512), (222529769/128), (652558713/512), (138619013/64)] := by
  rw [weights_succ, row_7]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_9 : weights (Free.row 9) (1/2) = ![(1010451269/64), (11844192149/1024), (17366284963/2048), (14756050111/1024)] := by
  rw [weights_succ, row_8]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_10 : weights (Free.row 10) (1/2) = ![(215125895055/2048), (39400595595/512), (231081009825/4096), (196348439899/2048)] := by
  rw [weights_succ, row_9]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_11 : weights (Free.row 11) (1/2) = ![(2862529848647/4096), (1048552345707/2048), (768708350829/2048), (1306335691833/2048)] := by
  rw [weights_succ, row_10]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_12 : weights (Free.row 12) (1/2) = ![(19044841467797/4096), (27904705628201/8192), (40914657873929/16384), (34764991067297/8192)] := by
  rw [weights_succ, row_11]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_13 : weights (Free.row 13) (1/2) = ![(506832774796297/16384), (92827101024477/4096), (544422740801929/32768), (462593425054071/16384)] := by
  rw [weights_succ, row_12]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_14 : weights (Free.row 14) (1/2) = ![(6744069307218723/32768), (617592659777047/4096), (3622126349139213/32768), (769425902084321/4096)] := by
  rw [weights_succ, row_13]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_15 : weights (Free.row 15) (1/2) = ![(701082923117015/512), (65742989140193685/65536), (96394204766712191/131072), (81905699370155339/65536)] := by
  rw [weights_succ, row_14]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_16 : weights (Free.row 16) (1/2) = ![(1194088984606685483/131072), (6834343613806275/1024), (1282650274584575093/262144), (1089861865051150711/131072)] := by
  rw [weights_succ, row_15]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_17 : weights (Free.row 17) (1/2) = ![(15888907094475964547/262144), (5820149198599887221/131072), (4266832562376251217/131072), (7251014850167927341/131072)] := by
  rw [weights_succ, row_16]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_18 : weights (Free.row 18) (1/2) = ![(105711287814971434593/262144), (154889310737595420833/524288), (227103028485307764189/1048576), (192968367986297754453/524288)] := by
  rw [weights_succ, row_17]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_19 : weights (Free.row 19) (1/2) = ![(2813252366585957221517/1048576), (16101591751920495489/8192), (3021901187427619870973/2097152), (2567695130457004342595/1048576)] := by
  rw [weights_succ, row_18]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_20 : weights (Free.row 20) (1/2) = ![(37433981941238862745135/2097152), (6856083892373268353959/524288), (20105162946268764868593/2097152), (4270815439710286249405/262144)] := by
  rw [weights_succ, row_19]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_21 : weights (Free.row 21) (1/2) = ![(31131738762152866803295/262144), (364916455648349352701269/4194304), (535050687663426825840011/8388608), (454630035878351766365639/4194304)] := by
  rw [weights_succ, row_20]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_22 : weights (Free.row 22) (1/2) = ![(6627972437672530105275639/8388608), (1213922022518257837747593/2097152), (7119545341019862828628569/16777216), (6049443965693009176948547/8388608)] := by
  rw [weights_succ, row_21]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_23 : weights (Free.row 23) (1/2) = ![(88193794302201121858729711/16777216), (32305622921534771024283303/8388608), (23683702792810365939757797/8388608), (40247860244600869050887025/8388608)] := by
  rw [weights_succ, row_22]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_24 : weights (Free.row 24) (1/2) = ![(586766573530767890242474717/16777216), (859736665937861640374105017/33554432), (1260569884419777860487024961/67108864), (1071100262077294932968962585/33554432)] := by
  rw [weights_succ, row_23]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_25 : weights (Free.row 25) (1/2) = ![(15615384938912655446705044577/67108864), (2859978650439667039977016239/16777216), (16773521938348192459676082689/134217728), (14252382169508636738702032767/67108864)] := by
  rw [weights_succ, row_24]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_26 : weights (Free.row 26) (1/2) = ![(207783007579277269902334693803/134217728), (9513933981224292051144844921/8388608), (111596763374110721827003882341/134217728), (23705810358940632341831949913/16777216)] := by
  rw [weights_succ, row_25]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_27 : weights (Free.row 27) (1/2) = ![(86400724364916598269037250677/8388608), (2025524262655415084419228610517/268435456), (2969880181717800377095520691847/536870912), (2523493128221357489787505162483/268435456)] := by
  rw [weights_succ, row_26]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_28 : weights (Free.row 28) (1/2) = ![(36789568617464982922290860477107/536870912), (3369029364836190214210928689995/67108864), (39518118747726809644564694309773/1073741824), (33578358384291208890373652926079/536870912)] := by
  rw [weights_succ, row_27]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_29 : weights (Free.row 29) (1/2) = ![(489533062731744533466885356752459/1073741824), (179317271213503805525079880451617/536870912), (131459992811574392269883210877801/536870912), (223401866875421974895201727445829/536870912)] := by
  rw [weights_succ, row_28]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_30 : weights (Free.row 30) (1/2) = ![(3256937068212284339268585119881161/1073741824), (4772099063764128634439318212323313/2147483648), (6996984778689965663940221181412725/4294967296), (5945304836197370525781155494390317/2147483648)] := by
  rw [weights_succ, row_29]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_31 : weights (Free.row 31) (1/2) = ![(86675567996174581765021078465353157/4294967296), (7937373140448892925060284878060861/536870912), (93103983474637349276205284901393877/8589934592), (79110013917257417948324842538568427/4294967296)] := by
  rw [weights_succ, row_30]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_32 : weights (Free.row 32) (1/2) = ![(1153331171299410429994775298238595159/8589934592), (211234147586282467233155563917904565/2147483648), (619434800347565307727142173606602153/8589934592), (131582704218231989612734222176302069/1073741824)] := by
  rw [weights_succ, row_31]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_33 : weights (Free.row 33) (1/2) = ![(959160710915082392899332136603762505/1073741824), (11242980345505066153658169076929153557/17179869184), (16484771437782894388750697012045225779/34359738368), (14007032236392633157842128317618817167/17179869184)] := by
  rw [weights_succ, row_32]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_34 : weights (Free.row 34) (1/2) = ![(204206093460226860838899028232032777503/34359738368), (37400619316823802520791822083551447383/8589934592), (219351325759761070099102539376036620369/68719476736), (186381782884195281321601145351946168811/34359738368)] := by
  rw [weights_succ, row_33]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_35 : weights (Free.row 35) (1/2) = ![(2717227684822957882682378911992494683991/68719476736), (995327774163522624558555152361181889667/34359738368), (729688675001671843316045892122111173917/34359738368), (1240026024243582616532989244868185727465/34359738368)] := by
  rw [weights_succ, row_34]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_36 : weights (Free.row 36) (1/2) = ![(18078124325429052999812605264626930410213/68719476736), (26488261320733772401693764333066259447241/137438953472), (38837827714529000723272993675486182287033/274877906944), (33000318314515625976744626538509292895697/137438953472)] := by
  rw [weights_succ, row_35]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_37 : weights (Free.row 37) (1/2) = ![(481105916815305310143255484374333284882425/274877906944), (88115192553670544947111814108748644705841/68719476736), (516787814193491830843647894059074899244729/549755813888), (439112158764433829397101906708102534670663/274877906944)] := by
  rw [weights_succ, row_36]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_38 : weights (Free.row 38) (1/2) = ![(6401739998798301805460763142212540061668339/549755813888), (586243624279930832091857073498375891077653/68719476736), (3438267027470461077779128729302692105350653/549755813888), (730369803319242311733870208810904301526481/68719476736)] := by
  rw [weights_succ, row_37]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_39 : weights (Free.row 39) (1/2) = ![(1330991835030106567881045366544943252284651/17179869184), (62405871595781194894449360387702352131504405/1099511627776), (91501229924623379188355359445756446707462479/2199023255552), (77748161814741534877238844528545678286059867/1099511627776)] := by
  rw [weights_succ, row_38]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_40 : weights (Free.row 40) (1/2) = ![(1133476965709534078472837364142684017814394363/2199023255552), (51899455815146437092470213202438371310284535/137438953472), (1217542880006972172194044664658109774661699045/4398046511104), (1034540420157725413817333945766596881246774087/2199023255552)] := by
  rw [weights_succ, row_39]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_order : L_half • weights (Free.row 40) (1/2) ≤ step (1/2) (weights (Free.row 40) (1/2)) := by
  rw [row_40]
  intro i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step, L_half, Pi.smul_apply, smul_eq_mul]

def margin_half : ℝ := (4407432260801/50000000000000000000)
private theorem prefactor : (C_half + margin_half) * L_half^41 ≤ select (weights (Free.row 40) (1/2)) := by
  rw [row_40]
  norm_num [vec0, vec1, vec2, vec3, select, C_half, L_half, margin_half]

theorem free_half {n : ℕ} (hn : 41 ≤ n) : (C_half + margin_half) * L_half^n ≤ (Free.poly n).eval (1/2) := by
  exact free_lower (by norm_num) (by norm_num [vec0, vec1, vec2, vec3, L_half]) hn prefactor row_order
#print axioms free_half
end CapRationalEndpoint
