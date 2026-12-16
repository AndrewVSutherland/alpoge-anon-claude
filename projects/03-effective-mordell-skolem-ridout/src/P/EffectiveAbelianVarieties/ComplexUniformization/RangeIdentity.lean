import P.EffectiveAbelianVarieties.ComplexUniformization.DepCondition
import P.EffectiveAbelianVarieties.ComplexUniformization.ModelConditionCongr
import P.EffectiveAbelianVarieties.ComplexUniformization.NontrivialTensorProduct
import P.EffectiveAbelianVarieties.ComplexUniformization.IdealMvPolynomial2
import P.EffectiveAbelianVarieties.ComplexUniformization.AddBound
import P.EffectiveAbelianVarieties.ComplexUniformization.OutEqCondition
import P.EffectiveAbelianVarieties.ComplexUniformization.RingAutEqIffSubMem
import P.EffectiveAbelianVarieties.ComplexUniformization.FromSpecDim
import P.EffectiveAbelianVarieties.ComplexUniformization.ExistsRingAutAlgebraicNumbers

set_option linter.unusedSectionVars false
namespace ThetaConstants.lab_2

open MvPolynomial AlgebraicNumberSetting AllData ChartsAndUniformization
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {e : AlgebraicNumbers →+* ℂ}
  {ι : Type} [Fintype ι] {Λ : AddSubgroup E} {f : E → ι → ℂ} {K : snocLast}

theorem existsZeroSmulEval (h : DimFinrankCondition e Λ f) {g : RingAut AlgebraicNumbers} {σ : RingAut ℂ} (hσ : ∀ x, σ (e x) = e (g x))
    (h₁ : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ w, RingAutCondition f σ z w)
    (h₂ : ∀ w w' (n : ℕ), n ≠ 0 → n • w ∈ Λ → n • w' ∈ Λ →
      ∃ z z', RingAutCondition f σ z w ∧ RingAutCondition f σ z' w' ∧ RingAutCondition f σ (z + z') (w + w')) :
    ∃ φ : E ⧸ Λ →+ E ⧸ Λ, AddSubgroupCondition_3 f σ φ := by
  have ex : ∀ z, ∃ w, RingAutCondition f σ z w := fun z => h.nontrivialTensorProduct (fun n => cNeZero_2 h (σ := σ) (z := z) (c := 0)
    (y := 0) (n.trans (zero_smul _ _).symm) rfl) fun p d hp k => by
      have cjImpl : ∀ y : ι → ℂ, eval₂ e (fun s => σ (y s)) p =
          σ (eval₂ (e.comp g.symm.toRingHom) y p) := fun y => by
        refine Eq.trans ?_ (eval₂_comp_left σ.toRingHom _ y p).symm
        congr 1
        exact RingHom.ext fun x => ((hσ _).trans (congrArg e (g.apply_symm_apply x))).symm
      have := Continuous.ext_on h.aevalIdentity_16 (LimitsEvalMonomialTheory.mvPolynomialEqSubtype (e.comp g.symm.toRingHom) (g := f)
        (fun s => (continuous_apply s).comp h.diff.continuous) p) (continuous_const (y := 0)) (by
          rintro z ⟨n, n0, hn⟩
          obtain ⟨w, c, hc⟩ := h₁ z n n0 hn
          refine σ.injective ?_
          rw [← cjImpl, hc, evalIdentity_92 e hp, k, mul_zero, map_zero])
      rw [cjImpl, congrFun this z, map_zero]
  have two : ∀ {z w : Fin 2 → E}, RingAutCondition f σ (z 0) (w 0) → RingAutCondition f σ (z 1) (w 1) →
      RingAutCondition (fun (z : Fin 2 → E) (x : Fin 2 → ι) => ∏ j, f (z j) (x j)) σ z w := by
    rintro z w ⟨c, a⟩ ⟨c', b⟩
    refine ⟨c * c', funext fun x => ?_⟩
    simp only [Fin.prod_univ_two, map_mul, congrFun a, congrFun b, Pi.smul_apply, smul_eq_mul]
    ring
  refine existsAddMonoidHomMk h ex (fun z w z' w' a b => ?_) fun _ _ => id
  obtain ⟨v, hvImpl⟩ := ex (z + z')
  let T : (Fin 2 → E) →L[ℂ] Fin 2 → E := .pi ![.proj 0 + .proj 1, .proj 1]
  have k := bGtContinuousLinearMap (h.pow 2) (T := T) (fun z m => Fin.forall_fin_two.2
    ⟨fun _ => Λ.add_mem (m 0 trivial) (m 1 trivial), fun _ => m 1 trivial⟩) hσ (fun w n n0 m => by
      obtain ⟨z, z', a, b, c⟩ := h₂ (w 0) (w 1) n n0 (m 0 trivial) (m 1 trivial)
      exact ⟨![z, z'], two a b, two c b⟩) (two (z := ![z, z']) (w := ![w, w']) a b)
  exact (subIff_19 h hvImpl).2
    ((subIff_19 (h.pow 2) (two (z := T ![z, z']) (w := ![v, w']) hvImpl b)).1 k 0 trivial)

theorem rangeIdentity_27 (h : DimFinrankCondition e Λ f) {Q : Type} [AddCommGroup Q] {L : AddSubgroup Q} (r : Q →+ E)
    (ker : ∀ a, r a ∈ Λ ↔ a ∈ L) (gEqInl : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ a, r a = z)
    (den : ∀ a, ∃ n : ℕ, n ≠ 0 ∧ n • a ∈ L) (Φ : DualCondition K →* AddMonoid.End (Q ⧸ L))
    (co : ∀ (g : DualCondition K) (σ : RingAut ℂ), (∀ x, σ (e x) = e (g.1 x)) → ∀ a a' : Q, Φ g a = a' →
      RingAutCondition f σ (r a) (r a')) :
    ∃ (A : OverSpecGrpGaloisData K) (c u : _) (π : Q ⧸ L →+ MatrixMvPolynomialMatrixZeroLocus A), DepCondition_6 e A c Λ f u ∧
      (∀ a : Q, Pt.map A e rfl (π a) = u (r a)) ∧ Function.Injective π ∧
      (∀ P, IsOfFinAddOrder P → P ∈ π.range) ∧ ∀ g y, π (Φ g y) = g • π y := by
  obtain ⟨A, c, u, k⟩ := h.rangeIdentity_10 K fun σ s => by
    obtain ⟨g₀, h₀⟩ := ThetaCharacteristics.existsRingAutAlgebraicNumbers_2 e (σ.toRingHom.comp e)
    obtain ⟨g, hg⟩ : ∃ g : DualCondition K, ∀ x, σ (e x) = e (g.1 x) :=
      ⟨⟨g₀, fun x hx => e.injective ((h₀ x).trans (s x hx))⟩, fun x => (h₀ x).symm⟩
    refine existsZeroSmulEval h hg (fun z n n0 m => ?_) fun w w' n n0 m m' => ?_
    · obtain ⟨a, rfl⟩ := gEqInl z n n0 m
      obtain ⟨a', q⟩ := QuotientAddGroup.mk_surjective (Φ g a)
      exact ⟨_, co g σ hg a a' q.symm⟩
    · have : ∀ a' : Q, ∃ a : Q, Φ g a = a' := fun a' => by
        obtain ⟨a, q⟩ := QuotientAddGroup.mk_surjective (Φ g⁻¹ a')
        refine ⟨a, ?_⟩
        rw [q]
        change (Φ g * Φ g⁻¹) _ = _
        rw [← map_mul, mul_inv_cancel, map_one]
        rfl
      obtain ⟨a', rfl⟩ := gEqInl w n n0 m
      obtain ⟨b', rfl⟩ := gEqInl w' n n0 m'
      obtain ⟨a, p⟩ := this a'
      obtain ⟨b, q⟩ := this b'
      refine ⟨_, _, co g σ hg a a' p, co g σ hg b b' q, ?_⟩
      rw [← map_add, ← map_add]
      exact co g σ hg _ _ ((map_add (Φ g) _ _).trans (congrArg₂ (· + ·) p q))
  have u0 : ∀ a, u (r a) = 0 ↔ a ∈ L := fun a => by rw [← ker, ← k.ker, AddMonoidHom.mem_ker]
  choose j hj using fun a : Q => (k.aMemIntermediateField (r a)).2 (by
    obtain ⟨n, n0, m⟩ := den a
    exact h.alg _ n n0 (map_nsmul r n a ▸ (ker _).2 m))
  let j' : Q →+ MatrixMvPolynomialMatrixZeroLocus A := .mk' j fun a b => injectiveTensorProduct A e (by
    beta_reduce
    rw [map_add, hj, hj, hj, map_add, map_add])
  have j0Impl : ∀ a, j' a = 0 ↔ a ∈ L := fun a => by
    rw [← u0, ← hj, ← (injectiveTensorProduct A e).eq_iff, map_zero]
    rfl
  refine ⟨A, c, u, QuotientAddGroup.lift L j' fun a m => (j0Impl a).2 m, k, hj,
    (injective_iff_map_eq_zero _).2 fun y q => ?_, fun P t => ?_, fun g y => injectiveTensorProduct A e ?_⟩
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact (QuotientAddGroup.eq_zero_iff a).2 ((j0Impl a).1 q)
  · obtain ⟨n, n0, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 t
    obtain ⟨z, q⟩ := k.surj (Pt.map A e rfl P)
    obtain ⟨a, rfl⟩ := gEqInl z n n0.ne' (by
      rw [← k.ker, AddMonoidHom.mem_ker, map_nsmul, q, ← map_nsmul, hn, map_zero])
    exact ⟨a, injectiveTensorProduct A e ((hj a).trans q)⟩
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨a', q⟩ := QuotientAddGroup.mk_surjective (Φ g a)
    obtain ⟨σ, s⟩ := ThetaCharacteristics.appEqRel e g.1
    rw [← q]
    exact (hj a').trans ((k.overSpec s (hj a) _).2 (co g σ s a a' q.symm)).symm

end ThetaConstants.lab_2
