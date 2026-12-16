import P.MilnorWoodMethod.GenericSimpleBranching.CentralTransport
import P.MilnorWoodMethod.GenericSimpleBranching.Isomorphic

noncomputable section

open Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.MarkedCurves.PointsLaurentSeriesTheory
open GenusImpl (MvPolynomialPolynomialConstBallData)
open PointedCurveAlgebra (existsMvPolynomialAeval_2 CoeffConditionCondition shift)

private theorem valueEqSum_2 (pl : MetricDistPData) {R : Type} [CommRing R] {g : ℕ} {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl)
    {p : ℕ → R} (hp : IsPointInProof C p) (k : ℕ) (a : Fin k → R) :
    valueImpl p (shift C k a) = p k + ∑ j, a j * p j := by
  obtain ⟨⟨χ, hχ⟩, hf, -⟩ := (pl R g C hC).2 p hp
  have mem : ∀ j, C.f j ∈ C.ring := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  have hs : shift C k a = ((⟨C.f k, mem k⟩ + ∑ j, a j • ⟨C.f j, mem j⟩ : C.ring) : R⸨X⸩) := by
    rw [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum]
    simp only [PointedCurveAlgebra.smulDefSubalgebraEq, shift]
  rw [hs, ← hχ, map_add, map_sum]
  simp only [map_smul, smul_eq_mul]
  simp only [hχ, hf]

private theorem isRootInProof_9 {A : Type} [CommRing A] [Algebra ℂ A] {k d : ℕ} (u : ComputableIrreducibleCondition k d) (φ f : A)
    (χ : A →ₐ[ℂ] ℂ) (h : existsMvPolynomialAeval_2 u.1 φ f = 0) : (u.F (χ φ)).IsRoot (χ f) := by
  have h' := congrArg χ h
  simp only [existsMvPolynomialAeval_2, map_add, map_sub, map_sum, map_smul, map_mul, map_pow, map_zero, smul_eq_mul] at h'
  simp only [ComputableIrreducibleCondition.F, IsRoot, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_finsetSum, eval_mul, mul_assoc]
  exact h'

theorem haInl : ArithmeticGeneratorsCondition_34 := by
  intro e finiteTypeEqSpec g n k d P S G M a a' hk hg hd hM hNormLeX ha ha'
  classical
  let C : P → MvPolynomialPolynomialConstBallData ℂ g := fun p => (M p).toMvPolynomialPolynomialConstBallData
  obtain ⟨w, hw₁, hw₂, hDerivativeEqPos, hw⟩ := e.arithmeticCondition_11 g k d P S G C a a' hk hg hd (fun p => ⟨(hM p).1.1, (hM p).2⟩)
    (fun j l => hNormLeX (Sum.inl (j, l))) ha ha'
  let T : Fin n → P → ℂ := fun i p => valueImpl ((M p).val i) (shift (C p) k (a p))
  let Y : Fin n → P → ℂ := fun i p => valueImpl ((M p).val i) (shift (C p) (k + 1) (a' p))
  have hvalImpl : ∀ i l, (fun p => (M p).val i l) ∈ S := fun i l => hNormLeX (Sum.inr (i, l))
  have hT : ∀ i, T i ∈ S := fun i => by
    have : T i = fun p => (M p).val i k + ∑ j, a p j * (M p).val i j := funext fun p =>
      valueEqSum_2 e.points (hM p).1.1 ((hM p).1.2 i) k (a p)
    rw [this]
    have hs : (∑ j : Fin k, (fun p => a p j) * fun p => (M p).val i j) ∈ S :=
      S.sum_mem fun j _ => S.mul_mem (ha j) (hvalImpl i j)
    convert S.add_mem (hvalImpl i k) hs using 1
    funext p
    simp [Finset.sum_apply]
  have hY : ∀ i, Y i ∈ S := fun i => by
    have : Y i = fun p => (M p).val i (k + 1) + ∑ j, a' p j * (M p).val i j := funext fun p =>
      valueEqSum_2 e.points (hM p).1.1 ((hM p).1.2 i) (k + 1) (a' p)
    rw [this]
    have hs : (∑ j : Fin (k + 1), (fun p => a' p j) * fun p => (M p).val i j) ∈ S :=
      S.sum_mem fun j _ => S.mul_mem (ha' j) (hvalImpl i j)
    convert S.add_mem (hvalImpl i (k + 1)) hs using 1
    funext p
    simp [Finset.sum_apply]
  let u : P → TopologicalSpaceCarrier k d n := fun p => (w p, fun i => (T i p, Y i p))
  let ev : P → S →+* ℂ := fun p => (Pi.evalRingHom (fun _ : P => ℂ) p).comp S.val.toRingHom
  obtain ⟨Θ, hΘ⟩ := finiteTypeEqSpec k hk
  let τ : Fin n → S := fun i => MvPolynomial.aeval
    (fun o : Option (CardZModCondition k) => o.elim (⟨T i, hT i⟩ : S) fun q => (⟨fun p => (w p).1 q, hw₁ q⟩ : S)) Θ
  have hτ : ∀ i p, (τ i).1 p = MvPolynomial.aeval (fun o : Option (CardZModCondition k) => o.elim (T i p) (w p).1) Θ := by
    intro i p
    change ev p (τ i) = _
    dsimp only [τ]
    rw [MvPolynomial.map_aeval, MvPolynomial.aeval_def, MvPolynomial.coe_eval₂Hom]
    congr 1
    funext o
    cases o <;> rfl
  let θ : S := ⟨_, hDerivativeEqPos⟩ * ((∏ i, τ i) * ∏ q ∈ Finset.univ.offDiag, ((⟨T q.1, hT q.1⟩ : S) - ⟨T q.2, hT q.2⟩))
  have hθ : ∀ p, θ.1 p = (orderEqLeadingCoeff (w p).2).discr * ((∏ i, (τ i).1 p) * ∏ q ∈ Finset.univ.offDiag, (T q.1 p - T q.2 p)) := by
    intro p
    change ev p θ = _
    simp only [θ, map_mul, map_prod, map_sub]
    rfl
  refine ⟨u, θ, τ, hw₁, hw₂, fun i => ⟨hT i, hY i⟩, fun p => ?_⟩
  have hAddIdentity_11 : (C p).IsAdmissibleImpl := (hM p).1.1
  obtain ⟨φ, hφ, -⟩ := e.leadingInProof.logBound_8 hAddIdentity_11 hg (a p)
  obtain ⟨f, hf, -⟩ := e.leadingInProof.logBound_8 hAddIdentity_11 (hg.trans k.le_succ) (a' p)
  have hplImpl : CoeffConditionCondition φ f (w p) := (hw p φ f hφ hf (w p)).2 rfl
  have oneLeExpExp : ∀ i, ((w p).F (T i p)).IsRoot (Y i p) := fun i => by
    obtain ⟨⟨χ, hχ⟩, -⟩ := (e.points ℂ g (C p) hAddIdentity_11).2 _ ((hM p).1.2 i)
    have h := isRootInProof_9 (w p) φ f χ hplImpl.2.2.1
    rwa [hχ, hχ, hφ, hf] at h
  have hgood : (w p).ValuationCondition ↔ (orderEqLeadingCoeff (w p).2).Separable :=
    ⟨fun h => h.2, (e.arithmeticCondition_9 (C p).ring g k d φ f (w p) (e.arithmeticCondition_3.1 g (C p) hAddIdentity_11) hk hplImpl).2.1⟩
  have hsep : ∀ i, (τ i).1 p ≠ 0 ↔ ((w p).F (T i p)).Separable := fun i => by
    rw [hτ]
    exact hΘ d (w p) (T i p)
  refine ⟨fun v => ⟨fun hvImpl => ?_, fun hvImpl => ?_⟩, ?_, fun i => ⟨oneLeExpExp i, hsep i⟩⟩
  · obtain ⟨hv₁, hv₂⟩ := hvImpl
    refine Prod.ext ((hw p φ f hφ hf v.1).1 (hv₁ φ f hφ hf)) (funext fun i => ?_)
    exact hv₂ i
  · subst hvImpl
    exact ⟨fun φ' f' hφ' hf' => (hw p φ' f' hφ' hf' (w p)).2 rfl, fun i => rfl⟩
  · rw [hθ, mul_ne_zero_iff, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.prod_ne_zero_iff,
      ← PointedCurveAlgebra.separableIffDiscr, ← hgood]
    simp only [TopologicalSpaceCarrier.ValuationCondition, u, ComputableIrreducibleCondition.aevalEqAlgebraMap, Set.mem_univ, true_and, Finset.mem_univ, forall_const,
      Finset.mem_offDiag, sub_ne_zero, hsep]
    constructor
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨h₁, fun i => ⟨h₂ i, oneLeExpExp i⟩, fun i j hij => by_contra fun h => h₃ (i, j) h hij⟩
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨h₁, fun i => (h₂ i).1, fun q hq h => hq (h₃ h)⟩

end Arithmetic.MilnorWood.MarkedCurves.PointsLaurentSeriesTheory
