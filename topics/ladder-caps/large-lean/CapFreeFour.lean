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
private theorem row_0 : weights (Free.row 0) 4 = ![1, 4, 16, 4] := by
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, weights, Free.row]
private theorem row_1 : weights (Free.row 1) 4 = ![41, 80, 164, 44] := by
  rw [weights_succ, row_0]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_2 : weights (Free.row 2) 4 = ![541, 1168, 2560, 676] := by
  rw [weights_succ, row_1]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_3 : weights (Free.row 3) 4 = ![8141, 17324, 37460, 9908] := by
  rw [weights_succ, row_2]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_4 : weights (Free.row 4) 4 = ![119881, 255724, 554008, 146476] := by
  rw [weights_succ, row_3]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_5 : weights (Free.row 5) 4 = ![1771241, 3776912, 8179796, 2162780] := by
  rw [weights_succ, row_4]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_6 : weights (Free.row 6) 4 = ![26155981, 55777120, 120804448, 31941028] := by
  rw [weights_succ, row_5]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_7 : weights (Free.row 7) 4 = ![386278781, 823724252, 1784042804, 471706388] := by
  rw [weights_succ, row_6]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_8 : weights (Free.row 8) 4 = ![5704595641, 12164843068, 26346957016, 6966214732] := by
  rw [weights_succ, row_7]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_9 : weights (Free.row 9) 4 = ![84246097721, 179651702240, 389094600116, 102877786556] := by
  rw [weights_succ, row_8]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_10 : weights (Free.row 10) 4 = ![1244155248541, 2653115367760, 5746190445472, 1519310087812] := by
  rw [weights_succ, row_9]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_11 : weights (Free.row 11) 4 = ![18373816780781, 39181489156556, 84860349559508, 22437332432180] := by
  rw [weights_succ, row_10]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_12 : weights (Free.row 12) 4 = ![271346474382121, 578636386787212, 1253226642108952, 331356904893676] := by
  rw [weights_succ, row_11]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_13 : weights (Free.row 13) 4 = ![4007273509640201, 8545363522510256, 18507783948862484, 4893513910252316] := by
  rw [weights_succ, row_12]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_14 : weights (Free.row 14) 4 = ![59179840144532461, 126198834702497728, 273324916039495648, 72267932365599844] := by
  rw [weights_succ, row_13]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_15 : weights (Free.row 15) 4 = ![873974155051422941, 1863717773786112572, 4036491345111992948, 1067260488907924052] := by
  rw [weights_succ, row_14]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_16 : weights (Free.row 16) 4 = ![12906943003367337241, 27523581723327488092, 59611332238921761880, 15761416079041309324] := by
  rw [weights_succ, row_15]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_17 : weights (Free.row 17) 4 = ![190611103005109312601, 406471173659441644544, 880346476055451795572, 232766264092454799740] := by
  rw [weights_succ, row_16]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_18 : weights (Free.row 18) 4 = ![2814964982749263596221, 6002809397297645266096, 13001050115724103947040, 3437516872078958937412] := by
  rw [weights_succ, row_17]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_19 : weights (Free.row 19) 4 = ![41571701381384493825101, 88650125753998974036524, 192000886820067457050644, 50765613702224016416372] := by
  rw [weights_succ, row_18]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_20 : weights (Free.row 20) 4 = ![613935294518345964614281, 1309194458137840466697388, 2835489457509811560953752, 749711966651328054704428] := by
  rw [weights_succ, row_19]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_21 : weights (Free.row 21) 4 = ![9066661534909150677780521, 19334322592785678299942096, 41874809001189272095972052, 11071825827559689229487324] := by
  rw [weights_succ, row_20]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_22 : weights (Free.row 22) 4 = ![133897419031908536291586061, 285531326380351158601677856, 618411619991013340077180256, 163509897945685473146904868] := by
  rw [weights_succ, row_21]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_23 : weights (Free.row 23) 4 = ![1977411283566366086159741501, 4216756907477258009720962460, 9132768384186496018228601780, 2414731512453820247544938900] := by
  rw [weights_succ, row_22]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_24 : weights (Free.row 24) 4 = ![29202619532522659114010023801, 62273513180376452886921769084, 134873691992411923663175637976, 35661011048850542344440402124] := by
  rw [weights_succ, row_23]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_25 : weights (Free.row 25) 4 = ![431267382081089657928790808441, 919661846512890247998228599840, 1991828986177049651193720224564, 526645592881647880985406850364] := by
  rw [weights_succ, row_24]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_26 : weights (Free.row 26) 4 = ![6369002432810511329060595634141, 13581663675882338332754094961168, 29415541693618803186675373217440, 7777557964403322175594875236356] := by
  rw [weights_succ, row_25]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_27 : weights (Free.row 27) 4 = ![94058103335807279883623659719341, 200575449448305761922636982923404, 434411839135728745503549543961940, 114859800798233299386509574349748] := by
  rw [weights_succ, row_26]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_28 : weights (Free.row 28) 4 = ![1389060044561080746778485466927081, 2962119507702819668516324840953804, 6415440108050923803685363321602328, 1696261718625707038471845199522156] := by
  rw [weights_succ, row_27]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_29 : weights (Free.row 29) 4 = ![20513786042520472041383879268525641, 43744895011066415518099381389301232, 94743899848293449062067859508119956, 25050572942655618631921353145793180] := by
  rw [weights_succ, row_28]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_30 : weights (Free.row 30) 4 = ![302949767683569226667335914138420781, 646029248500263601137313814986660480, 1399187960183542791667038807563769568, 369949517733459668257105105019050468] := by
  rw [weights_succ, row_29]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_31 : weights (Free.row 31) 4 = ![4473994295801477893637422771751713181, 9540628450753734386594002589241259772, 20663356174459250933870551579148047604, 5463453709602481455000812126679407828] := by
  rw [weights_succ, row_30]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_32 : weights (Free.row 32) 4 = ![66072422210178123420699228036099911641, 140897012707458648991398376879155277468, 305158635253374808699841639808090732376, 80684863761533231987744193278924634892] := by
  rw [weights_succ, row_31]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_33 : weights (Free.row 33) 4 = ![975764537924603158054314394718199738521, 2080782025246712867217072369137513115200, 4506615086314224775055821135392047410676, 1191562624347895647567547212134107280636] := by
  rw [weights_succ, row_32]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_34 : weights (Free.row 34) 4 = ![14410194172123836257814469116921702502141, 30729209607725158219033912681293484747120, 66554169503778969430850110707336030164512, 17597123196975003547191780014220683429572] := by
  rw [weights_succ, row_33]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_35 : weights (Free.row 35) 4 = ![212811275679253136315499525243727435879181, 453812226200650141029195350723697098204396, 982879033043936703987947418383948233915028, 259876181479745689846859941944039246939380] := by
  rw [weights_succ, row_34]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_36 : weights (Free.row 36) 4 = ![3142819487043472881749277412851226853960521, 6701947081561656852864521692417735937847532, 14515261790510830259441001176674145167101592, 3837879006956278346095268337974617915440556] := by
  rw [weights_succ, row_35]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_37 : weights (Free.row 37) 4 = ![46413491468502730231300395326259315558519401, 98975065216055789511713402669913911426586896, 214362925409606609842727321771001110219264084, 56678204166947432001488299740037322615061596] := by
  rw [weights_succ, row_36]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_38 : weights (Free.row 38) 4 = ![685439363978010647103407721397237539091203661, 1461674259033370798341378913825981155736892128, 3165734414807782409674448361851394515944809568, 837029729641701955960534784565163666007744164] := by
  rw [weights_succ, row_37]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_39 : weights (Free.row 39) 4 = ![10122641215419342477302753049161249030540774141, 21586160462303698549400321662221887111071526492, 46751901551765468049073372828944136037492809268, 12361343811112399832780666989762221795900552212] := by
  rw [weights_succ, row_38]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_40 : weights (Free.row 40) 4 = ![149492238936241806956299437161598046473778845241, 318786706836085329033092663234320785674019060412, 690437039974714531900636669657354762312231212760, 182553636275183965670256991439186544711510567244] := by
  rw [weights_succ, row_39]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_order : L_four • weights (Free.row 40) 4 ≤ step 4 (weights (Free.row 40) 4) := by
  rw [row_40]
  intro i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step, L_four, Pi.smul_apply, smul_eq_mul]

def margin_four : ℝ := (3624236804539/100000000000000000000)
private theorem prefactor : (C_four + margin_four) * L_four^41 ≤ select (weights (Free.row 40) 4) := by
  rw [row_40]
  norm_num [vec0, vec1, vec2, vec3, select, C_four, L_four, margin_four]

theorem free_four {n : ℕ} (hn : 41 ≤ n) : (C_four + margin_four) * L_four^n ≤ (Free.poly n).eval 4 := by
  exact free_lower (by norm_num) (by norm_num [vec0, vec1, vec2, vec3, L_four]) hn prefactor row_order
#print axioms free_four
end CapRationalEndpoint
