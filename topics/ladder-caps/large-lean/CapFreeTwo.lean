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
private theorem row_0 : weights (Free.row 0) 2 = ![1, 2, 4, 2] := by
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, weights, Free.row]
private theorem row_1 : weights (Free.row 1) 2 = ![17, 24, 34, 18] := by
  rw [weights_succ, row_0]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_2 : weights (Free.row 2) 2 = ![171, 248, 360, 190] := by
  rw [weights_succ, row_1]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_3 : weights (Free.row 3) 2 = ![1787, 2586, 3746, 1978] := by
  rw [weights_succ, row_2]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_4 : weights (Free.row 4) 2 = ![18617, 26946, 39040, 20614] := by
  rw [weights_succ, row_3]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_5 : weights (Free.row 5) 2 = ![194005, 280796, 406818, 214810] := by
  rw [weights_succ, row_4]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_6 : weights (Free.row 6) 2 = ![2021655, 2926076, 4239312, 2238462] := by
  rw [weights_succ, row_5]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_7 : weights (Free.row 7) 2 = ![21066967, 30491622, 44176394, 23326234] := by
  rw [weights_succ, row_6]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_8 : weights (Free.row 8) 2 = ![219531541, 317742598, 460346856, 243074582] := by
  rw [weights_succ, row_7]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_9 : weights (Free.row 9) 2 = ![2287661921, 3311085224, 4797114650, 2532995770] := by
  rw [weights_succ, row_8]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_10 : weights (Free.row 10) 2 = ![23838930099, 34503668784, 49989065160, 26395468910] := by
  rw [weights_succ, row_9]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_11 : weights (Free.row 11) 2 = ![248417208467, 359550745170, 520918680882, 275058011226] := by
  rw [weights_succ, row_10]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_12 : weights (Free.row 12) 2 = ![2588669424593, 3746753400682, 5428312596464, 2866283974630] := by
  rw [weights_succ, row_11]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_13 : weights (Free.row 13) 2 = ![26975624720941, 39043615495476, 56566559669234, 29868549498330] := by
  rw [weights_succ, row_12]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_14 : weights (Free.row 14) 2 = ![281103613374447, 406859952587524, 589460466019872, 311249777422814] := by
  rw [weights_succ, row_13]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_15 : weights (Free.row 15) 2 = ![2929283094260623, 4239746215068222, 6142562726673082, 3243425796460826] := by
  rw [weights_succ, row_14]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_16 : weights (Free.row 16) 2 = ![30525041436913453, 44180922339163950, 64009512132135896, 33798613397422646] := by
  rw [weights_succ, row_15]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_17 : weights (Free.row 17) 2 = ![318090851837067833, 460394042407990528, 667020887813249322, 352203607936690682] := by
  rw [weights_succ, row_16]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_18 : weights (Free.row 18) 2 = ![3314714256213060939, 4797606366331500664, 6950792936223698904, 3670191436110260814] := by
  rw [weights_succ, row_17]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_19 : weights (Free.row 19) 2 = ![34541485669540804427, 49994189164305887658, 72431798351394292642, 38245789861750688090] := by
  rw [weights_succ, row_18]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_20 : weights (Free.row 20) 2 = ![359944821796549624745, 520972076353897693010, 754786606442537253792, 398546088838197512710] := by
  rw [weights_succ, row_19]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_21 : weights (Free.row 21) 2 = ![3750859936299672315397, 5428869012126514658572, 7865368998588104139202, 4153110329330079711770] := by
  rw [weights_succ, row_20]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_22 : weights (Free.row 22) 2 = ![39086408276461124618823, 56572357883547471016332, 81962277756263569441008, 43278119872832852218558] := by
  rw [weights_succ, row_21]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_23 : weights (Free.row 23) 2 = ![407305881291151044966727, 589520887196825345038998, 854100421251793621948650, 450986251557014304581658] := by
  rw [weights_succ, row_22]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_24 : weights (Free.row 24) 2 = ![4244393083164652575320005, 6143192354766657574489046, 8900283759216827923206472, 4699571046318038607501398] := by
  rw [weights_succ, row_23]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_25 : weights (Free.row 25) 2 = ![44229345737186950077510161, 64016073267754337442322008, 92746764927804415989955258, 48972597153770851944626490] := by
  rw [weights_succ, row_24]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_26 : weights (Free.row 26) 2 = ![460898645815583448730615395, 667089259128066440139700544, 966481815331507233570922344, 510326420932507686707423278] := by
  rw [weights_succ, row_25]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_27 : weights (Free.row 27) 2 = ![4802864663133254309410631939, 6951505409941919571695794434, 10071371223498675969418995602, 5317934335482345897985171546] := by
  rw [weights_succ, row_26]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_28 : weights (Free.row 28) 2 = ![50048984048445153014161902593, 72439222792485018691238672058, 104950260535140484575711245008, 55416346159044423150123882022] := by
  rw [weights_succ, row_27]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_29 : weights (Free.row 29) 2 = ![521543074804733367572846019805, 754863973963752385578494358500, 1093650203330260979748428481810, 577474490636126882311544441434] := by
  rw [weights_succ, row_28]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_30 : weights (Free.row 30) 2 = ![5434819188607006647724440984351, 7866175218647746165498870245524, 11396548814129345933157689967936, 6017661041353732800171947405214] := by
  rw [weights_succ, row_29]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_31 : weights (Free.row 31) 2 = ![56634362605446776112567661064191, 81970679095408994526134867104494, 118759475815331952387598461534362, 62707955062631902427478306891034] := by
  rw [weights_succ, row_30]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_32 : weights (Free.row 32) 2 = ![590167016862124327262349084371677, 854187968688243902756008226322430, 1237551238182442156789713336228408, 653457813777502955842274897683574] := by
  rw [weights_succ, row_31]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_33 : weights (Free.row 33) 2 = ![6149925447531066112933178463979241, 8901196060636440254636085570040496, 12896091504381441679443616658157002, 6809456853765754195090364007489658] := by
  rw [weights_succ, row_32]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_34 : weights (Free.row 34) 2 = ![64086236488248405082010422292175867, 92756271703947419839760414341174920, 134385689220943254905533948861642872, 70958984138929537905680712112977422] := by
  rw [weights_succ, row_33]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_35 : weights (Free.row 35) 2 = ![667820405672804651289788048288078267, 966580882142859552022920309147383898, 1400386579240092395743743704411842818, 739438921217968877277625945944566106] := by
  rw [weights_succ, row_34]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_36 : weights (Free.row 36) 2 = ![6959124434070491660189876154772953305, 10072403564322093618057836404097547682, 14592942021464469104493210647654786432, 7705436102939141670291172390538320966] := by
  rw [weights_succ, row_35]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_37 : weights (Free.row 37) 2 = ![72518617995935714681963449172776118965, 104961018200206583300793506512723261884, 152067978941487085250104612397981679074, 80295672614420020578242459460970927770] := by
  rw [weights_succ, row_36]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_38 : weights (Free.row 38) 2 = ![755691323795516048846624912440088032887, 1093762305220498387985866787047529269276, 1584647577255836462385314570288717552400, 836733308078804719434968668136824328318] := by
  rw [weights_succ, row_37]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_39 : weights (Free.row 39) 2 = ![7874796743807568164943547729371161437111, 11397716988981192040645976765132427395910, 16513061866029136684629999381470605715914, 8719307106504857190274795407796180574234] := by
  rw [weights_succ, row_38]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_40 : weights (Free.row 40) 2 = ![82060521013818517691964682272291344241781, 118771648959616992278103797582387294223270, 172076880755727892219461256029650586216104, 90860870104606663552827821435784261111446] := by
  rw [weights_succ, row_39]
  ext i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step]
private theorem row_order : L_two • weights (Free.row 40) 2 ≤ step 2 (weights (Free.row 40) 2) := by
  rw [row_40]
  intro i
  fin_cases i <;> norm_num [vec0, vec1, vec2, vec3, step, L_two, Pi.smul_apply, smul_eq_mul]

def margin_two : ℝ := (7351262341913/100000000000000000000)
private theorem prefactor : (C_two + margin_two) * L_two^41 ≤ select (weights (Free.row 40) 2) := by
  rw [row_40]
  norm_num [vec0, vec1, vec2, vec3, select, C_two, L_two, margin_two]

theorem free_two {n : ℕ} (hn : 41 ≤ n) : (C_two + margin_two) * L_two^n ≤ (Free.poly n).eval 2 := by
  exact free_lower (by norm_num) (by norm_num [vec0, vec1, vec2, vec3, L_two]) hn prefactor row_order
#print axioms free_two
end CapRationalEndpoint
