import Overlap.Graph

namespace Overlap

open Filter Asymptotics
open scoped Topology

private theorem factorial_cast_tendsto :
    Tendsto (fun m : ℕ => (m.factorial:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp factorial_tendsto_atTop

private theorem succ_cast_tendsto :
    Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop := by
  simpa only [Nat.cast_succ,Function.comp_def] using
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)

private theorem log_div_self_atTop :
    Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
  (isLittleO_iff_tendsto (fun x (h : x=0) => by simp [h])).mp Real.isLittleO_log_id_atTop

/-- The contribution of the missing factor in `(M-1) log(n!)` tends to zero
after division by `M=m!`. -/
theorem log_factorial_div_factorial :
    Tendsto (fun m : ℕ => Real.log ((m+1).factorial:ℝ) / (m.factorial:ℝ))
      atTop (𝓝 0) := by
  have ha := log_div_self_atTop.comp factorial_cast_tendsto
  have hs := (log_div_self_atTop.comp succ_cast_tendsto).const_mul 2
  have hb : Tendsto (fun m : ℕ => Real.log ((m:ℝ)+1) / (m.factorial:ℝ))
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa [Function.comp_def] using hs)
    · exact Eventually.of_forall (fun m =>
        div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])) (by positivity))
    · filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
      have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
      have hfm : (m:ℝ) ≤ m.factorial := by exact_mod_cast Nat.self_le_factorial m
      have hlog : 0 ≤ Real.log ((m:ℝ)+1) := Real.log_nonneg (by linarith)
      calc
        _ ≤ Real.log ((m:ℝ)+1) / (((m:ℝ)+1)/2) :=
          div_le_div_of_nonneg_left hlog (by positivity) (by linarith)
        _ = 2*(Real.log ((m:ℝ)+1)/((m:ℝ)+1)) := by field_simp
  have hc := hb.add ha
  rw [zero_add] at hc
  apply hc.congr
  intro m
  change Real.log ((m:ℝ)+1) / (m.factorial:ℝ) +
    Real.log (m.factorial:ℝ) / (m.factorial:ℝ) = _
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
    Real.log_mul (by positivity) (by positivity),add_div]

private theorem log_decay :
    Tendsto (fun m : ℕ => (3:ℝ)^(-(m:ℝ)/3)*Real.log ((m:ℝ)+1)) atTop (𝓝 0) := by
  let b : ℝ := Real.log 3 / 3
  have hb : 0 < b := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hg (s : ℝ) := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s b hb).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hx := (hg 1).add (hg 0)
  have ht : Tendsto (fun m : ℕ => ((m:ℝ)+1)*Real.exp (-b*m)) atTop (𝓝 0) := by
    rw [zero_add] at hx
    apply hx.congr
    intro m
    change (m:ℝ)^(1:ℝ)*Real.exp (-b*m)+(m:ℝ)^(0:ℝ)*Real.exp (-b*m) = _
    simp [add_mul]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
  · intro m
    exact mul_nonneg (by positivity)
      (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m]))
  · intro m
    dsimp
    have he : (3:ℝ)^(-(m:ℝ)/3) = Real.exp (-b*m) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      congr 1
      dsimp [b]
      ring
    rw [he,mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_right
      ((Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)) (by positivity)

theorem normalized_log_tendsto (h : LogEstimate) :
    Tendsto (fun m : ℕ => Real.log (HamiltonianCount m:ℝ) / (m.factorial:ℝ) -
      Real.log ((m+1).factorial:ℝ)) atTop (𝓝 0) := by
  let f (m : ℕ) : ℝ := Real.log (HamiltonianCount m:ℝ) -
    ((m.factorial:ℝ)-1)*Real.log ((m+1).factorial:ℝ)
  let g (m : ℕ) : ℝ := (3:ℝ)^(-(m:ℝ)/3)*Real.log ((m:ℝ)+1)
  have hb : (fun m : ℕ => f m / (m.factorial:ℝ)) =O[atTop] g := by
    have hh : f =O[atTop] (fun m : ℕ => (m.factorial:ℝ)*g m) := by
      simpa only [LogEstimate,f,g,Nat.cast_succ,mul_assoc] using h
    have ht := hh.mul (isBigO_refl (fun m : ℕ => (m.factorial:ℝ)⁻¹) atTop)
    have he : (fun m : ℕ => ((m.factorial:ℝ)*g m)*(m.factorial:ℝ)⁻¹) = g := by
      funext m
      field_simp
    simpa only [div_eq_mul_inv,he] using ht
  have hc := (hb.trans_tendsto log_decay).sub log_factorial_div_factorial
  rw [sub_zero] at hc
  apply hc.congr
  intro m
  dsimp [f]
  field_simp
  ring

theorem eventually_hamiltonianCount_pos (h : LogEstimate) :
    ∀ᶠ m in atTop, 0 < HamiltonianCount m := by
  have hl := Real.tendsto_log_atTop.comp (factorial_cast_tendsto.comp (tendsto_add_atTop_nat 1))
  have hbig := hl.eventually_gt_atTop (1:ℝ)
  have hsmall := (normalized_log_tendsto h).eventually (Ioi_mem_nhds (by norm_num : (-1:ℝ)<0))
  filter_upwards [hbig,hsmall] with m hm hs
  change (1:ℝ) < Real.log ((m+1).factorial:ℝ) at hm
  change (-1:ℝ) < Real.log (HamiltonianCount m:ℝ)/(m.factorial:ℝ) -
    Real.log ((m+1).factorial:ℝ) at hs
  by_contra! hz
  have hzero : HamiltonianCount m=0 := by omega
  simp [hzero] at hs
  linarith

/-- Raising the Hamiltonian cycle count to the reciprocal of `M=m!` and
dividing by `n!=(m+1)!` gives a sequence converging to one. -/
theorem root_limit (h : LogEstimate) :
    Tendsto (fun m : ℕ => (HamiltonianCount m:ℝ)^((1:ℝ)/(m.factorial:ℝ)) /
      ((m+1).factorial:ℝ)) atTop (𝓝 1) := by
  have ht := Real.continuous_exp.continuousAt.tendsto.comp (normalized_log_tendsto h)
  rw [Real.exp_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_hamiltonianCount_pos h] with m hm
  have hp : 0 < (HamiltonianCount m:ℝ) := by exact_mod_cast hm
  change Real.exp (Real.log (HamiltonianCount m:ℝ)/(m.factorial:ℝ) -
    Real.log ((m+1).factorial:ℝ)) = _
  rw [Real.exp_sub,Real.exp_log (by positivity),Real.rpow_def_of_pos hp]
  congr 2
  ring

end Overlap

#print axioms Overlap.root_limit
