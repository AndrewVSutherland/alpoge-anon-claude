import P.SiegelModularVarieties.AnalyticZeroLoci.ZeroLocusAnalyticAt

set_option autoImplicit false
noncomputable section
namespace PureShimura.Z.arithmeticInProof_3
open Matrix MvPolynomial Filter Topology Metric
variable {s N i : ℕ} {A : CsImpl s → Fin s → CsImpl s} {p : CsImpl s} {f g : CsImpl s → ℂ}

theorem eNNRealIdentity (l l' : List (Fin s)) (f : CsImpl s → ℂ) : mulIdentity_9 A (l ++ l') f = mulIdentity_9 A l (mulIdentity_9 A l' f) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (fun g p => fderiv ℂ g p (A p a)) ih
theorem idealIdentity_2 (h : f =ᶠ[𝓝 p] g) (l : List (Fin s)) : mulIdentity_9 A l f =ᶠ[𝓝 p] mulIdentity_9 A l g := by
  induction l with
  | nil => exact h
  | cons a l ih => exact (ih.fderiv (𝕜 := ℂ)).mono fun x e => DFunLike.congr_fun e _
theorem analyticAtGtPolynomial (hA : AnalyticAt ℂ A p) (hf : AnalyticAt ℂ f p) (l : List (Fin s)) : AnalyticAt ℂ (mulIdentity_9 A l f) p := by
  induction l with
  | nil => exact hf
  | cons a l ih => exact (ih.fderiv.contDiffAt.clm_apply (n := ⊤) (analyticAt_pi_iff.1 hA a).contDiffAt).analyticAt
theorem mvPolynomialInProof_20 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {f : CsImpl s → F} (hf : AnalyticAt ℂ f p) :
    ∀ᶠ x in 𝓝 p, DifferentiableAt ℂ f x := hf.eventually_analyticAt.mono fun _ h => h.differentiableAt
theorem natDegreeNeEval {ι : Type} (T : Finset ι) (c : ι → ℂ) {f : ι → CsImpl s → ℂ} (hA : AnalyticAt ℂ A p) (hf : ∀ j ∈ T, AnalyticAt ℂ (f j) p)
    (l : List (Fin s)) : mulIdentity_9 A l (fun w => ∑ j ∈ T, c j * f j w) =ᶠ[𝓝 p] fun w => ∑ j ∈ T, c j * mulIdentity_9 A l (f j) w := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    filter_upwards [ih.fderiv (𝕜 := ℂ), (eventually_all_finset T).2 fun j m => mvPolynomialInProof_20 (analyticAtGtPolynomial hA (hf j m) l)] with x e d
    refine (DFunLike.congr_fun e _).trans ?_
    rw [fderiv_fun_sum fun j m => (d j m).const_mul _, ContinuousLinearMap.sum_apply]
    exact Finset.sum_congr rfl fun j m => by rw [fderiv_const_mul (d j m)]; rfl
theorem add (hA : AnalyticAt ℂ A p) (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) (l : List (Fin s)) :
    mulIdentity_9 A l (fun w => f w + g w) p = mulIdentity_9 A l f p + mulIdentity_9 A l g p := by
  simpa using (natDegreeNeEval Finset.univ (fun _ => 1) (f := ![f, g]) hA (by simp [hf, hg]) l).self_of_nhds
theorem valuationIdentity_13 (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) (a : Fin s) :
    mulIdentity_9 A [a] (fun w => f w * g w) =ᶠ[𝓝 p] fun w => mulIdentity_9 A [a] f w * g w + f w * mulIdentity_9 A [a] g w := by
  filter_upwards [mvPolynomialInProof_20 hf, mvPolynomialInProof_20 hg] with x d e
  show fderiv ℂ (fun w => f w * g w) x (A x a) = fderiv ℂ f x (A x a) * g x + f x * fderiv ℂ g x (A x a)
  rw [fderiv_fun_mul d e, add_comm, mul_comm]; rfl
theorem subringGt_4 (L : CsImpl N →L[ℂ] ℂ) (v : CsImpl N) : L v = ∑ j, L (Pi.single j 1) * v j := by
  conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
  simp only [map_smul, smul_eq_mul, mul_comm]
theorem differentialEqAevalAeval {z : CsImpl s → CsImpl N} {F : CsImpl N → ℂ} (hz : AnalyticAt ℂ z p) (hF : AnalyticAt ℂ F (z p)) (c : CsImpl N) (a : Fin s) :
    mulIdentity_9 A [a] (fun w => F (z w)) =ᶠ[𝓝 p] fun w => ∑ j, mulIdentity_9 (hasFDerivAtIdentity N) [j] F (z w) * mulIdentity_9 A [a] (fun w => z w j - c j) w := by
  filter_upwards [mvPolynomialInProof_20 hz, hz.continuousAt.eventually (mvPolynomialInProof_20 hF)] with x d e
  show fderiv ℂ (F ∘ z) x (A x a) = ∑ j, fderiv ℂ F (z x) (Pi.single j 1) * fderiv ℂ (fun w => z w j - c j) x (A x a)
  rw [fderiv_comp x e d, ContinuousLinearMap.comp_apply, subringGt_4]
  exact Finset.sum_congr rfl fun j _ => by rw [fderiv_sub_const, fderiv_apply d]; rfl
theorem cardLeFactorial (hf : AnalyticAt ℂ f p) {l l' : List (Fin s)} (h : l.Perm l') : mulIdentity_9 (hasFDerivAtIdentity s) l f =ᶠ[𝓝 p] mulIdentity_9 (hasFDerivAtIdentity s) l' f := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact idealIdentity_2 ih [a]
  | swap a b l =>
    filter_upwards [(analyticAtGtPolynomial (A := hasFDerivAtIdentity s) analyticAt_const hf l).eventually_analyticAt] with x e
    have k : ∀ a b, mulIdentity_9 (hasFDerivAtIdentity s) (b :: a :: l) f x = fderiv ℂ (fderiv ℂ (mulIdentity_9 (hasFDerivAtIdentity s) l f)) x (Pi.single b 1) (Pi.single a 1) :=
      fun a b => (DFunLike.congr_fun (fderiv_clm_apply e.fderiv.differentiableAt (differentiableAt_const (Pi.single a 1)))
        (Pi.single b 1)).trans (by simp)
    rw [k, k]
    exact e.contDiffAt.isSymmSndFDerivAt le_rfl _ _
  | trans _ _ a b => exact a.trans b
variable {x y : ℝ}
theorem normIff_10 : FrameValuationCondition A 0 f p x ↔ ‖f p‖ ≤ x :=
  ⟨fun h => h [] le_rfl, fun h l e => by rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 e)]; exact h⟩
theorem addIffMulIdentity : FrameValuationCondition A (i + 1) f p x ↔ ‖f p‖ ≤ x ∧ ∀ a, FrameValuationCondition A i (mulIdentity_9 A [a] f) p x := by
  refine ⟨fun h => ⟨h [] (Nat.zero_le _), fun a l e => eNNRealIdentity l [a] f ▸ h (l ++ [a]) (by simpa using e)⟩, fun h l e => ?_⟩
  induction l using List.reverseRecOn with
  | nil => exact h.1
  | append_singleton l a _ => rw [eNNRealIdentity]; exact h.2 a l (by simpa using e)
theorem idealIdentitySelfOfNhds (e : f =ᶠ[𝓝 p] g) (h : FrameValuationCondition A i g p x) : FrameValuationCondition A i f p x := fun l a => by rw [(idealIdentity_2 e l).self_of_nhds]; exact h l a
theorem powGt_26 (hA : AnalyticAt ℂ A p) (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) (a : FrameValuationCondition A i f p x) (b : FrameValuationCondition A i g p y) :
    FrameValuationCondition A i (fun w => f w * g w) p (2 ^ i * (x * y)) := by
  have k : ‖f p * g p‖ ≤ x * y := norm_mul_le_of_le (a [] (Nat.zero_le _)) (b [] (Nat.zero_le _))
  induction i generalizing f g with
  | zero => exact normIff_10.2 (k.trans_eq (by simp))
  | succ i ih =>
    refine addIffMulIdentity.2 ⟨k.trans (le_mul_of_one_le_left ((norm_nonneg _).trans k) (one_le_pow₀ one_le_two)),
      fun c => idealIdentitySelfOfNhds (valuationIdentity_13 hf hg c) fun l e => ?_⟩
    rw [add hA ((analyticAtGtPolynomial hA hf _).fun_mul hg) (hf.fun_mul (analyticAtGtPolynomial hA hg _)), pow_succ', mul_assoc, two_mul]
    exact norm_add_le_of_le (ih (analyticAtGtPolynomial hA hf _) hg ((addIffMulIdentity.1 a).2 c) (fun l e => b l (e.trans i.le_succ))
      (norm_mul_le_of_le (a [c] (by simp)) (b [] (Nat.zero_le _))) l e) (ih hf (analyticAtGtPolynomial hA hg _) (fun l e => a l (e.trans i.le_succ))
        ((addIffMulIdentity.1 b).2 c) (norm_mul_le_of_le (a [] (Nat.zero_le _)) (b [c] (by simp))) l e)

end PureShimura.Z.arithmeticInProof_3
