module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Bounded
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.HaveIIsDomain

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ValuationConditionCondition_4
open MvPolynomial Arithmetic.V.EffectiveForm

theorem mvPolynomialIdentity_7 {A B σ : Type} [CommRing A] [CommRing B] (k : A →+* B) (x : σ → A) (p : MvPolynomial σ ℤ) :
    k (aeval x p) = aeval (k ∘ x) p := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem isIntegralInProof_12 {K : Type} [CommRing K] [Algebra ℚ K] {B S : Subalgebra ℚ K} (h : B ≤ S) {x : K}
    (hx : IsIntegral B x) : IsIntegral S x := by
  obtain ⟨p, hm, hp⟩ := hx
  exact ⟨p.map (Subalgebra.inclusion h).toRingHom, hm.map _, by rw [Polynomial.eval₂_map]; exact hp⟩

theorem specialisesIdentity {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] [IsAlgClosed L]
    {r : ℕ} {ι : Type} [Fintype ι] (y : Fin r → K) (hy : AlgebraicIndependent ℚ y) (w : ι → K)
    (hw : ∀ i, IsIntegral (Algebra.adjoin ℚ (Set.range y)) (w i)) (t : ι → ℤ) (P : MvPolynomial (Option (Fin r)) ℚ)
    (hP : aeval (fun o : Option (Fin r) => o.elim (∑ i, (t i : K) * w i) y) P = 0)
    (hgen : ∀ Q : MvPolynomial (Option (Fin r)) ℚ,
      aeval (fun o : Option (Fin r) => o.elim (∑ i, (t i : K) * w i) y) Q = 0 → P ∣ Q)
    (y' : Fin r → L) (α : L) (hα : aeval (fun o : Option (Fin r) => o.elim α y') P = 0) :
    ∃ v : ι → L, Specialises (Sum.elim y w) (Sum.elim y' v) ∧ ∑ i, (t i : L) * v i = α := by
  classical
  set u : K := ∑ i, (t i : K) * w i with starProjectionInProof
  let castAddEqEval : MvPolynomial (Option (Fin r)) ℚ →ₐ[ℚ] K := aeval fun o => o.elim u y
  let hYIdentity : MvPolynomial (Option (Fin r)) ℚ →ₐ[ℚ] L := aeval fun o => o.elim α y'
  have hkerImpl : ∀ p, castAddEqEval p = 0 → hYIdentity p = 0 := fun p hp => by
    obtain ⟨q, rfl⟩ := hgen p hp
    rw [map_mul, show hYIdentity P = 0 from hα, zero_mul]
  let S0 : Subalgebra ℚ K := castAddEqEval.range
  let f : MvPolynomial (Option (Fin r)) ℚ →+* S0 := castAddEqEval.rangeRestrict.toRingHom
  have hf : Function.Surjective f := castAddEqEval.rangeRestrict_surjective
  let hAevalEqRingHom : S0 →+* L := RingHom.liftOfSurjective f hf ⟨hYIdentity.toRingHom, fun p hp =>
    RingHom.mem_ker.mpr (hkerImpl p (by simpa [f] using congrArg Subtype.val (RingHom.mem_ker.mp hp)))⟩
  have hOneIdentity_22 : ∀ p, hAevalEqRingHom (f p) = hYIdentity p := fun p => RingHom.liftOfSurjective_comp_apply f hf _ p
  let S1 : Subalgebra ℚ K := Algebra.adjoin ℚ (Set.range (Sum.elim y w))
  have hInclusion : ∀ k, y k ∈ S0 := fun k => ⟨X (some k), by simp [castAddEqEval]⟩
  have hSubalgebraIdentity_29 : u ∈ S1 := Subalgebra.sum_mem _ fun i _ =>
    Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) (Algebra.subset_adjoin ⟨Sum.inr i, rfl⟩)
  have hByIdentity_113 : S0 ≤ S1 := by
    rintro _ ⟨p, rfl⟩
    change castAddEqEval p ∈ S1
    induction p using MvPolynomial.induction_on with
    | C a => simpa [castAddEqEval] using S1.algebraMap_mem a
    | add p q hp hq => rw [map_add]; exact S1.add_mem hp hq
    | mul_X p o hp =>
      rw [map_mul]
      refine S1.mul_mem hp ?_
      cases o with
      | none => rw [show castAddEqEval (X none) = u by simp [castAddEqEval]]; exact hSubalgebraIdentity_29
      | some k => rw [show castAddEqEval (X (some k)) = y k by simp [castAddEqEval]]; exact Algebra.subset_adjoin ⟨Sum.inl k, rfl⟩
  letI : Algebra S0 S1 := (Subalgebra.inclusion hByIdentity_113).toRingHom.toAlgebra
  let χ : S1 →ₐ[S0] K := { toRingHom := S1.val.toRingHom, commutes' := fun _ => rfl }
  have hAdjoinEqAdjoinLe_2 : Algebra.adjoin ℚ (Set.range y) ≤ S0 := Algebra.adjoin_le (by rintro _ ⟨k, rfl⟩; exact hInclusion k)
  have hIntegrableIdentity_2 : ∀ s : S1, IsIntegral S0 (s : K) := by
    have hle : S1 ≤ (integralClosure S0 K).restrictScalars ℚ := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
      cases j with
      | inl k => exact isIntegral_algebraMap (R := S0) (A := K) (x := ⟨y k, hInclusion k⟩)
      | inr i => exact isIntegralInProof_12 hAdjoinEqAdjoinLe_2 (hw i)
    intro s
    have := hle s.2
    rwa [Subalgebra.mem_restrictScalars, mem_integralClosure_iff] at this
  obtain ⟨ψ, hψ, -⟩ := IsDomainFiniteTypeCondition_2.castSuccEqLast (R := S0) (S := S1) (F := K) (L := L) Subtype.val_injective χ 1
    one_ne_zero (fun s => ⟨0, by rw [pow_zero, one_smul]; exact hIntegrableIdentity_2 s⟩) hAevalEqRingHom (by rw [map_one]; exact one_ne_zero)
  have hSubalgebraEqRingHom_2 : ∀ s : S0, ψ (Subalgebra.inclusion hByIdentity_113 s) = hAevalEqRingHom s := fun s => RingHom.congr_fun hψ s
  let rangeEqTop : Fin r ⊕ ι → S1 := fun j => ⟨Sum.elim y w j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  let v : ι → L := fun i => ψ (rangeEqTop (Sum.inr i))
  have hgy : ∀ k, ψ (rangeEqTop (Sum.inl k)) = y' k := fun k => by
    have : rangeEqTop (Sum.inl k) = Subalgebra.inclusion hByIdentity_113 (f (X (some k))) := Subtype.ext (by simp [rangeEqTop, f, castAddEqEval])
    rw [this, hSubalgebraEqRingHom_2, hOneIdentity_22]
    simp [hYIdentity]
  have hgu : ψ ⟨u, hSubalgebraIdentity_29⟩ = α := by
    have : (⟨u, hSubalgebraIdentity_29⟩ : S1) = Subalgebra.inclusion hByIdentity_113 (f (X none)) := Subtype.ext (by simp [f, castAddEqEval])
    rw [this, hSubalgebraEqRingHom_2, hOneIdentity_22]
    simp [hYIdentity]
  have hcomp : ψ ∘ rangeEqTop = Sum.elim y' v := by
    funext j
    cases j with
    | inl k => exact hgy k
    | inr i => rfl
  refine ⟨v, fun F hF => ?_, ?_⟩
  · have h1 : ((aeval rangeEqTop F : S1) : K) = 0 := by
      rw [← hF]
      exact mvPolynomialIdentity_7 S1.val.toRingHom rangeEqTop F
    have h0 : aeval rangeEqTop F = 0 := Subtype.ext h1
    calc aeval (Sum.elim y' v) F = aeval (ψ ∘ rangeEqTop) F := by rw [hcomp]
      _ = ψ (aeval rangeEqTop F) := (mvPolynomialIdentity_7 ψ rangeEqTop F).symm
      _ = 0 := by rw [h0, map_zero]
  · have hsum : (∑ i, (t i : S1) * rangeEqTop (Sum.inr i)) = ⟨u, hSubalgebraIdentity_29⟩ := Subtype.ext (by simp [rangeEqTop, u])
    calc ∑ i, (t i : L) * v i = ψ (∑ i, (t i : S1) * rangeEqTop (Sum.inr i)) := by simp [v, map_sum]
      _ = α := by rw [hsum, hgu]

end Corollaries.LogCotangent.ValuationConditionCondition_4
