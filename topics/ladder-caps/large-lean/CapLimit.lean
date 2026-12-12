import CapPolynomialTail
import CapSeries
noncomputable section
namespace CapSum
open Polynomial Filter Topology

abbrev mass (n : ℕ) : ℝ[X] := C (1/(23:ℝ)^n)

private theorem mass_next (n : ℕ) : mass (n+1)*23 = mass n := by
  have hh : (1/(23:ℝ)^(n+1))*23 = 1/23^n := by rw [pow_succ]; field_simp
  simpa only [map_mul,show (C (23:ℝ):ℝ[X]) = 23 by exact map_natCast _ 23] using congrArg (fun x : ℝ => (C x : ℝ[X])) hh

def accum (m : ℕ) : ℝ[X] := ∑ i ∈ Finset.range m, mass (i+1)*cut (out i)

theorem balance (n : ℕ) : K*d*D*accum n = residue (Z 0) - mass n*residue (Z n) := by
  induction n with
  | zero => simp [accum,mass]
  | succ n ih =>
    have ha : accum (n+1) = accum n + mass (n+1)*cut (out n) := Finset.sum_range_succ _ n
    rw [ha,mul_add,ih]
    linear_combination mass (n+1)*residue_step n + residue (Z n)*mass_next n

def aggregate (k : ℕ) : ℝ := ∑' n, tailValue (out n) k / 23^(n+1)

theorem accum_coeff (m j : ℕ) : (accum m).coeff j =
    ∑ i ∈ Finset.range m, tailValue (out i) j / 23^(i+1) := by
  induction m with
  | zero => simp [accum]
  | succ m ih =>
    have ha : accum (m+1) = accum m + mass (m+1)*cut (out m) := Finset.sum_range_succ _ m
    rw [ha,coeff_add,ih,Finset.sum_range_succ,coeff_C_mul,cut_coeff]
    simp only [tailValue,div_eq_mul_inv,mul_comm,one_mul]

theorem accum_tendsto (j : ℕ) :
    Tendsto (fun n => (accum n).coeff j) atTop (𝓝 (aggregate j)) := by
  simpa only [accum_coeff,aggregate] using (output_tail_sum j).hasSum.tendsto_sum_nat

theorem d_val : d = C (200794:ℝ) := by norm_num [MarkedAggregate.den]; exact (map_natCast _ 200794).symm
theorem K_val : K = C (2555156180:ℝ) := by norm_num [resolventScale]; exact (map_natCast _ 2555156180).symm

theorem residual_vanishes (j : ℕ) :
    Tendsto (fun n => (mass n * residue (Z n)).coeff j) atTop (𝓝 0) := by
  have ht := (cv_tail Z_converges j).mul_left (200794:ℝ)
  have hz := Z_converges.1.mul_right ((cut D).coeff j)
  have h := (ht.sub hz).tendsto_atTop_zero
  apply h.congr'
  filter_upwards with n
  simp only [mass,residue,d_val,coeff_C_mul,coeff_sub,cut_coeff,tailValue]
  ring

theorem convolution_limit (j : ℕ) :
    Tendsto (fun n => 1022062472*(D*accum n).coeff j) atTop (𝓝 (N.coeff j)) := by
  have hc (n : ℕ) : (2555156180*200794:ℝ) *
      (1022062472*(D*accum n).coeff j - N.coeff j) =
      -1022062472 * (mass n*residue (Z n)).coeff j := by
    have h1 := congrArg (fun p : ℝ[X] => p.coeff j) (balance n)
    have h2 := congrArg (fun p : ℝ[X] => p.coeff j) residue_zero
    rw [K_val,d_val] at h1 h2
    simp only [mul_assoc, coeff_C_mul, coeff_sub] at h1 h2
    have hcast : (1022062472 : ℝ[X]) = C (1022062472:ℝ) := (map_natCast _ 1022062472).symm
    rw [hcast,coeff_C_mul] at h2
    simp only [mass,coeff_C_mul]
    linear_combination (1022062472:ℝ) * h1 + h2
  have h := (residual_vanishes j).const_mul (-1022062472/(2555156180*200794):ℝ)
  have h' := h.add_const (N.coeff j)
  simp only [mul_zero,zero_add] at h'
  apply h'.congr'
  filter_upwards with n
  linarith [hc n]

#print axioms convolution_limit
end CapSum
