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
private theorem row_0 : weights (Free.row 0) 3 = ![1, 3, 9, 3] := by
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, weights, Free.row]
private theorem row_1 : weights (Free.row 1) 3 = ![28, 48, 84, 30] := by
  rw [weights_succ, row_0]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_2 : weights (Free.row 2) 3 = ![328, 600, 1104, 390] := by
  rw [weights_succ, row_1]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_3 : weights (Free.row 3) 3 = ![4192, 7608, 13896, 4914] := by
  rw [weights_succ, row_2]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_4 : weights (Free.row 4) 3 = ![52960, 96216, 175896, 62190] := by
  rw [weights_succ, row_3]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_5 : weights (Free.row 5) 3 = ![670048, 1217160, 2224872, 786642] := by
  rw [weights_succ, row_4]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_6 : weights (Free.row 6) 3 = ![8475808, 15396792, 28144536, 9950958] := by
  rw [weights_succ, row_5]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_7 : weights (Free.row 7) 3 = ![107217760, 194766792, 356022888, 125877714] := by
  rw [weights_succ, row_6]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_8 : weights (Free.row 8) 3 = ![1356285088, 2463765048, 4503626904, 1592330862] := by
  rw [weights_succ, row_7]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_9 : weights (Free.row 9) 3 = ![17156765536, 31166189256, 56970076776, 20142701394] := by
  rw [weights_succ, row_8]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_10 : weights (Free.row 10) 3 = ![217030026400, 394246741560, 720661324440, 254801584878] := by
  rw [weights_succ, row_9]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_11 : weights (Free.row 11) 3 = ![2745391173472, 4987151048904, 9116237369448, 3223194656466] := by
  rw [weights_succ, row_10]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_12 : weights (Free.row 12) 3 = ![34728709266592, 63086572337208, 115318778727576, 40772838213486] := by
  rw [weights_succ, row_11]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_13 : weights (Free.row 13) 3 = ![439311985522528, 798033901584072, 1458762007565928, 515769139968594] := by
  rw [weights_succ, row_12]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_14 : weights (Free.row 14) 3 = ![5557218356130976, 10094986690218552, 18453079526270616, 6524387739515886] := by
  rw [weights_succ, row_13]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_15 : weights (Free.row 15) 3 = ![70297822220902240, 127699783271664840, 233428168705014888, 82532342625441234] := by
  rw [weights_succ, row_14]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_16 : weights (Free.row 16) 3 = ![889254927971011744, 1615379509457910840, 2952824750330183832, 1044019431584125038] := by
  rw [weights_succ, row_15]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_17 : weights (Free.row 17) 3 = ![11248916423553517408, 20434263024747862728, 37352707064162755176, 13206659823917732178] := by
  rw [weights_succ, row_16]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_18 : weights (Free.row 18) 3 = ![142296788832882926752, 258489787025156615736, 472505090207315303064, 167061894087580402926] := by
  rw [weights_succ, row_17]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_19 : weights (Free.row 19) 3 = ![1800029029440833072992, 3269849757507233769672, 5977105217255487785064, 2113303199162024832210] := by
  rw [weights_succ, row_18]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_20 : weights (Free.row 20) 3 = ![22770046558358887726240, 41363016928903120740408, 75609316213858785375384, 26732908997471140583790] := by
  rw [weights_succ, row_19]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_21 : weights (Free.row 21) 3 = ![288037032619908476917600, 523234795584317056186056, 956444380772045748694632, 338166536515180888746066] := by
  rw [weights_succ, row_20]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_22 : weights (Free.row 22) 3 = ![3643617150621311892968608, 6618826953090486514160184, 12098851032100018598006424, 4277746444634625764347374] := by
  rw [weights_succ, row_21]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_23 : weights (Free.row 23) 3 = ![46091107867440806576684896, 83726981853402906448331976, 153048310220388756949242984, 54112730470487289057657810] := by
  rw [weights_succ, row_22]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_24 : weights (Free.row 24) 3 = ![583044303676584532653223072, 1059131405000221114933888056, 1936033859675570079751923864, 684516400602539256030323310] := by
  rw [weights_succ, row_23]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_25 : weights (Free.row 25) 3 = ![7375406575762753866394216288, 13397823595526522185689731784, 24490483432406785659719432808, 8659010525247970620039708498] := by
  rw [weights_succ, row_24]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_26 : weights (Free.row 26) 3 = ![93297579300214466377651946656, 169480081743784900961978676792, 309800252591398233492041106072, 109534940595077100310840071918] := by
  rw [weights_succ, row_25]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_27 : weights (Free.row 27) 3 = ![1180197757759490903037010693984, 2143892842227798038959632228552, 3918918006277271441636221837416, 1385597485553752903232793696978] := by
  rw [weights_succ, row_26]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_28 : weights (Free.row 28) 3 = ![14929291390707370035523671776416, 27119862532896959532448132409400, 49573614648339524254451810606232, 17527561356610339109659852417902] := by
  rw [weights_succ, row_27]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_29 : weights (Free.row 29) 3 = ![188852876531282169793511156873056, 343061429804932185368094174916296, 627097394067853037523411289736808, 221720528734188402939086247073362] := by
  rw [weights_succ, row_28]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_30 : weights (Free.row 30) 3 = ![2388955245145753189809455784735904, 4339665972754935511889011436608056, 7932670321426000124898956704265880, 2804725190343029700690325549965294] := by
  rw [weights_succ, row_29]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_31 : weights (Free.row 31) 3 = ![30219858273453743141247737562079072, 54896001470627239347405974204628168, 100346866409755867115563336185982056, 35479274013348338498038669077180882] := by
  rw [weights_succ, row_30]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_32 : weights (Free.row 32) 3 = ![382275823677857442943777698466040992, 694424639219412761913239798308179000, 1269369983908176407439847524707356824, 448806495855054077604825844635759726] := by
  rw [weights_succ, row_31]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_33 : weights (Free.row 33) 3 = ![4835721069445075684629408198332794720, 8784347978659832404762746570424273608, 16057304166006235207090499114922955368, 5677322220457776395891593604464799058] := by
  rw [weights_succ, row_32]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_34 : weights (Free.row 34) 3 = ![61171010074602081284811774871963493536, 111120437052643003047162458827336826424, 203122037190295333131597149993900534424, 71817114708859326634654872967100524782] := by
  rw [weights_succ, row_33]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_35 : weights (Free.row 35) 3 = ![773802380205620727049353334388939779936, 1405653733295548202251921293655942518984, 2569457585519321309132355844279201331304, 908473707291107536391344353040267806930] := by
  rw [weights_succ, row_34]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_36 : weights (Free.row 36) 3 = ![9788462261480468586250929178141097376928, 17781269317647236590418855846391933202488, 32503180723800917648349573264359599375512, 11492030558245711340391313061760579026286] := by
  rw [weights_succ, row_35]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_37 : weights (Free.row 37) 3 = ![123822303853558704777003466382326879262560, 224929889244796960491908288678435256526536, 411159445914939935913382079934150339403368, 145372139327455858322329690659531211719762] := by
  rw [weights_succ, row_36]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_38 : weights (Free.row 38) 3 = ![1566330085567915994963520886311472578598048, 2845323029074450758790663159071121697055288, 5201093745305043775015138059998203179441816, 1838931665342461043571134811120569632879086] := by
  rw [weights_succ, row_37]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_39 : weights (Free.row 39) 3 = ![19813796550391705461844524508934197683666784, 35992829441046283143637431844181664766489800, 65792909335342368979568961969157300695221352, 23262157972249876807469832654920648560058322] := by
  rw [weights_succ, row_38]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_40 : weights (Free.row 40) 3 = ![250640996656826147958567680786137422152101024, 455302880528701632399410924112051741292647480, 832268582491143445917511596093385445408094360, 294262154339016820325097265799610462504388206] := by
  rw [weights_succ, row_39]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_order : step 3 (weights (Free.row 40) 3) ≤ L_three • weights (Free.row 40) 3 := by
  rw [row_40]
  intro i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step, L_three, Pi.smul_apply, smul_eq_mul]

private theorem prefactor : select (weights (Free.row 40) 3) ≤ C_three * L_three^41 := by
  rw [row_40]
  norm_num [vec0, vec1, vec2, vec3, select, C_three, L_three]

theorem free_three {n : ℕ} (hn : 41 ≤ n) : (Free.poly n).eval 3 ≤ C_three * L_three^n := by
  exact free_upper (by norm_num) (by norm_num [vec0, vec1, vec2, vec3, L_three]) hn prefactor row_order
#print axioms free_three
end CapRationalEndpoint
