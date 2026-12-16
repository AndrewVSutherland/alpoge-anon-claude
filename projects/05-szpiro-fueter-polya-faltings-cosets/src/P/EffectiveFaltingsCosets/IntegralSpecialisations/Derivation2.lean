module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.IntegralAt
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.DerivationIdentity
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.InjectiveEval
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.DerivationEqZero
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.LamIffSubmodule
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.ExistsEtaleChart

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.CorollariesLogCotangentCondition_12
open MvPolynomial

theorem tMemSubmodule {E K : Type} [Field E] [Field K] [Algebra E K] {g m p : ℕ}
    (e : Fin m → Fin g → E) (lam : Fin p → Fin g → E)
    (hLamEqZero : ∀ t : Fin g → E, (∀ i, ∑ a, lam i a * t a = 0) → t ∈ Submodule.span E (Set.range e))
    (t : Fin g → K) (ht : ∀ i, ∑ a, lam i a • t a = 0) :
    t ∈ Submodule.span K (Set.range fun j a => algebraMap E K (e j a)) := by
  classical
  obtain ⟨p', mvPolynomialInProof_1020, expInProof_154⟩ := CorollariesLogCotangentCondition_10.lamIffSubmodule_2 (K := K) e
  refine (expInProof_154 t).1 fun i' => ?_
  let KInProof : Fin p → (Fin g → E) →ₗ[E] E := fun i => ∑ a, lam i a • LinearMap.proj a
  let FractionRingMvPolynomialCarrier : (Fin g → E) →ₗ[E] E := ∑ a, mvPolynomialInProof_1020 i' a • LinearMap.proj a
  have hkerImpl : ⨅ i, LinearMap.ker (KInProof i) ≤ LinearMap.ker FractionRingMvPolynomialCarrier := by
    intro s hs
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hs ⊢
    have hs' : ∀ i, ∑ a, lam i a * s a = 0 := fun i => by simpa [KInProof] using hs i
    have hK := (expInProof_154 fun a => algebraMap E K (s a)).2 (CorollariesLogCotangentCondition_10.algebraMapMemSubmodule (hLamEqZero s hs')) i'
    simp only [Algebra.smul_def, ← map_mul, ← map_sum] at hK
    simpa [FractionRingMvPolynomialCarrier] using (algebraMap E K).injective (hK.trans (map_zero _).symm)
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 (mem_span_of_iInf_ker_le_ker hkerImpl)
  have hcoefImpl : ∀ a, mvPolynomialInProof_1020 i' a = ∑ i, μ i * lam i a := by
    intro a
    have := congrArg (fun F : (Fin g → E) →ₗ[E] E => F (Pi.single a 1)) hμ
    simpa [FractionRingMvPolynomialCarrier, KInProof, Pi.single_apply] using this.symm
  simp_rw [hcoefImpl, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  simp [← Finset.smul_sum, ht]

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : LogForms ρ}

theorem lamIdentity_49 {E L : Type} [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L]
    [IsScalarTower k E L] (lam : Fin ω.g → E) (o : Fin (r + 1)) (x : Fin (r + 1) → L) (D : L → L) :
    ∑ a, lam a • ω.value a o x D = ∑ l, (∑ a, lam a • aeval x (ω.c a o l)) * D (x l) := by
  simp only [LogForms.value, Finset.smul_sum, Finset.sum_mul, smul_mul_assoc]
  exact Finset.sum_comm

theorem mapOneMapZeroGt {L L' : Type} [Field L] [Field L'] [Algebra k L] [Algebra k L'] (f : L →ₐ[k] L')
    {o : Fin (r + 1)} {x : Fin (r + 1) → L} (h : ω.AevalCondition o x) : ω.AevalCondition o fun l => f (x l) :=
  ⟨h.1, show f (x o) = 1 by rw [h.2.1, map_one], fun i => by rw [CharZeroMvPolynomialCondition.aevalIdentity_21, h.2.2 i, map_zero]⟩

theorem valueEqAlgebraMap {L L' : Type} [Field L] [Field L'] [Algebra k L] [Algebra k L'] (f : L →ₐ[k] L')
    (a : Fin ω.g) (o : Fin (r + 1)) (x : Fin (r + 1) → L) (D : L → L) (D' : L' → L')
    (h : ∀ l, D' (f (x l)) = f (D (x l))) : ω.value a o (fun l => f (x l)) D' = f (ω.value a o x D) := by
  simp only [LogForms.value, h, CharZeroMvPolynomialCondition.aevalIdentity_21, map_sum, map_mul]

def derivationInProof_66 {E L : Type} [Field E] [Field L] [Algebra E L] (x : L) : Derivation E L L →ₗ[L] L where
  toFun D := D x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem derivationIdentity_76 {E L : Type} [Field E] [Field L] [Algebra E L] (x : L) (D : Derivation E L L) :
    derivationInProof_66 x D = D x := rfl

theorem sumIdentity_9 {E L : Type} [Field E] [Field L] [Algebra E L] {m : ℕ} (c : Fin m → L)
    (D : Fin m → Derivation E L L) (x : L) : (∑ j, c j • D j) x = ∑ j, c j * D j x := by
  rw [← derivationIdentity_76, map_sum]
  rfl

theorem lamEqZero_8 {E K K₂ : Type} [Field E] [CharZero E] [Field K] [Field K₂] [Algebra k E]
    [Algebra E K] [Algebra k K] [IsScalarTower k E K] [Algebra E K₂] [Algebra k K₂] [IsScalarTower k E K₂]
    (i' : K →ₐ[E] K₂) (lam : Fin ω.g → E) {o : Fin (r + 1)} {β : Fin (r + 1) → K}
    (h1 : ∀ D : Derivation E K K, ∑ a, lam a • ω.value a o β D = 0) (D : Derivation E K₂ K₂) :
    ∑ a, lam a • ω.value a o (fun l => i' (β l)) D = 0 := by
  obtain ⟨h, -, derivationInProof_135⟩ := derivationEqZero_4 (E := E) β
  have hmapImpl : ∀ q : MvPolynomial (Fin (r + 1)) k, aeval (fun l => i' (β l)) q = i' (aeval β q) := fun q =>
    CharZeroMvPolynomialCondition.aevalIdentity_21 (i'.restrictScalars k) β q
  let a : Fin (r + 1) → (⊤ : Subalgebra E K) := fun l => ⟨∑ a, lam a • aeval β (ω.c a o l), trivial⟩
  have ha : ∀ D₀ : Derivation E K K, ∑ l, (a l : K) * D₀ (β l) = 0 := fun D₀ =>
    (lamIdentity_49 lam o β D₀).symm.trans (h1 D₀)
  have := derivationInProof_135 ⊤ (fun _ => trivial) (fun _ => trivial) a ha K₂ (i'.comp Subalgebra.topEquiv.toAlgHom) D
  rw [lamIdentity_49]
  simpa [a, hmapImpl, map_sum] using this

theorem rangeIdentity_14 {E K₂ : Type} [Field E] [Field K₂] [Algebra k E] [Algebra k K₂] [Algebra E K₂]
    [IsScalarTower k E K₂] {m p m' : ℕ} (e : Fin m → Fin ω.g → E) (lam : Fin p → Fin ω.g → E)
    (hLamEqZero : ∀ t : Fin ω.g → E, (∀ i, ∑ a, lam i a * t a = 0) → t ∈ Submodule.span E (Set.range e))
    (o' : Fin (r + 1)) (z' : Fin (r + 1) → K₂) (σ : Fin m' → Fin (r + 1)) (D' : Fin m → Derivation E K₂ K₂)
    (hkerImpl : ∀ D : Derivation E K₂ K₂, (∀ a, ω.value a o' z' D = 0) → ∀ l, D (z' l) = 0)
    (valueInProof_5 : ∀ j a, ω.value a o' z' (D' j) = -algebraMap E K₂ (e j a))
    (hσ : ∀ α : Fin m → K₂, (∀ s, ∑ j, α j * D' j (z' (σ s)) = 0) → ∀ l, ∑ j, α j * D' j (z' l) = 0)
    (l : Fin (r + 1)) :
    ∃ (A : Fin p → K₂) (B : Fin m' → K₂), ∀ D : Derivation E K₂ K₂,
      D (z' l) = ∑ j, A j * ∑ a, lam j a • ω.value a o' z' D + ∑ s, B s * D (z' (σ s)) := by
  classical
  let ltOfLtOfEq : Fin ω.g → Derivation E K₂ K₂ →ₗ[K₂] K₂ := fun a => ∑ l, aeval z' (ω.c a o' l) • derivationInProof_66 (z' l)
  have hValueIdentity_16 : ∀ a D, ltOfLtOfEq a D = ω.value a o' z' D := fun a D => by
    simp [ltOfLtOfEq, derivationIdentity_76, LogForms.value, smul_eq_mul]
  let θ : Fin p → Derivation E K₂ K₂ →ₗ[K₂] K₂ := fun j => ∑ a, algebraMap E K₂ (lam j a) • ltOfLtOfEq a
  have hθ : ∀ j D, θ j D = ∑ a, lam j a • ω.value a o' z' D := fun j D => by
    simp [θ, hValueIdentity_16, Algebra.smul_def]
  let KInProof : Fin p ⊕ Fin m' → Derivation E K₂ K₂ →ₗ[K₂] K₂ := Sum.elim θ fun s => derivationInProof_66 (z' (σ s))
  have key : derivationInProof_66 (z' l) ∈ Submodule.span K₂ (Set.range KInProof) := by
    refine mem_span_of_iInf_ker_le_ker fun D hD => ?_
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hD
    have hLamEqInl : ∀ j, ∑ a, lam j a • ω.value a o' z' D = 0 := fun j => (hθ j D).symm.trans (hD (Sum.inl j))
    obtain ⟨α', hα'⟩ := (Submodule.mem_span_range_iff_exists_fun K₂).1
      (tMemSubmodule e lam hLamEqZero (fun a => ω.value a o' z' D) hLamEqInl)
    have hzeroImpl : ∀ l, D (z' l) + ∑ j, α' j * D' j (z' l) = 0 := by
      have hk := hkerImpl (D + ∑ j, α' j • D' j) fun a => by
        rw [← hValueIdentity_16 a, map_add, map_sum]
        simp only [map_smul]
        simp only [hValueIdentity_16, valueInProof_5, smul_eq_mul, mul_neg, Finset.sum_neg_distrib]
        have h3 := congrFun hα' a
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h3
        rw [← h3, add_neg_cancel]
      intro l
      have h := hk l
      rwa [Derivation.add_apply, sumIdentity_9] at h
    have hs : ∀ s, ∑ j, α' j * D' j (z' (σ s)) = 0 := fun s => by
      have h := hzeroImpl (σ s)
      rwa [show D (z' (σ s)) = 0 from hD (Sum.inr s), zero_add] at h
    rw [LinearMap.mem_ker, derivationIdentity_76]
    have h := hzeroImpl l
    rwa [hσ α' hs l, add_zero] at h
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K₂).1 key
  refine ⟨fun j => c (Sum.inl j), fun s => c (Sum.inr s), fun D => ?_⟩
  have h6Impl := congrArg (fun F : Derivation E K₂ K₂ →ₗ[K₂] K₂ => F D) hc
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, Fintype.sum_sum_type, KInProof,
    Sum.elim_inl, Sum.elim_inr, hθ, derivationIdentity_76, smul_eq_mul] at h6Impl
  exact h6Impl.symm

theorem ncardEqAlgebraMap (hρ : Homogeneous ρ) (G : ω.GroupLaw) (hspImpl : ω.ValuationIdentityElimCondition)
    {E K K₀ : Type} [Field E] [IsAlgClosed E] [CharZero E] [Field K] [Field K₀] [Algebra k E] [Algebra E K]
    [Algebra k K] [IsScalarTower k E K] [Algebra E K₀] [Algebra k K₀] [IsScalarTower k E K₀]
    {m p : ℕ} (e : Fin m → Fin ω.g → E) (lam : Fin p → Fin ω.g → E)
    (hLamEqZero : ∀ t : Fin ω.g → E, (∀ i, ∑ a, lam i a * t a = 0) → t ∈ Submodule.span E (Set.range e))
    {o : Fin (r + 1)} {β : Fin (r + 1) → K} (hβ : ω.AevalCondition o β)
    (h1 : ∀ (D : Derivation E K K) i, ∑ a, lam i a • ω.value a o β D = 0)
    (h2 : ∀ j, ∃ D : Derivation E K K, ∀ a, ω.value a o β D = algebraMap E K (e j a))
    {finiteIndexInProof_14 : Fin (r + 1)} {ζ : Fin (r + 1) → K₀} (hζ : ω.AevalCondition finiteIndexInProof_14 ζ) :
    ∃ (K₂ : Type) (_ : Field K₂) (_ : Algebra k K₂) (_ : Algebra E K₂) (_ : IsScalarTower k E K₂)
      (i : K₀ →ₐ[E] K₂) (β₂ z' : Fin (r + 1) → K₂) (o' : Fin (r + 1)) (j₀ : Fin G.n) (m' : ℕ)
      (σ : Fin m' → Fin (r + 1)) (A : Fin (r + 1) → Fin p → K₂) (B : Fin (r + 1) → Fin m' → K₂),
      ω.AevalCondition o β₂ ∧ ω.AevalCondition o' z' ∧
      (∀ (D : Derivation E K₂ K₂) i, ∑ a, lam i a • ω.value a o β₂ D = 0) ∧
      aeval (Sum.elim (fun l => i (ζ l)) β₂) (G.law j₀ o') ≠ 0 ∧
      (∀ l, z' l * aeval (Sum.elim (fun l => i (ζ l)) β₂) (G.law j₀ o') =
        aeval (Sum.elim (fun l => i (ζ l)) β₂) (G.law j₀ l)) ∧
      Function.Injective (eval₂Hom (i : K₀ →+* K₂) fun s => z' (σ s)) ∧
      ∀ (D : Derivation E K₂ K₂) l, D (z' l) =
        ∑ i, A l i * ∑ a, lam i a • ω.value a o' z' D + ∑ s, B l s * D (z' (σ s)) := by
  classical
  obtain ⟨K₂, _, _, _, _, i, i', fIdentity⟩ := derivationIdentity_56 k E K₀ K
  choose arithmeticInProof_15 hDj using h2
  choose D' hValueNonneg_52 fIdentityArithmetic_2 using fun j => fIdentity (arithmeticInProof_15 j)
  set ζ₂ : Fin (r + 1) → K₂ := fun l => i (ζ l)
  set β₂ : Fin (r + 1) → K₂ := fun l => i' (β l)
  have hζ₂ : ω.AevalCondition finiteIndexInProof_14 ζ₂ := mapOneMapZeroGt (i.restrictScalars k) hζ
  have hOneBound_49 : ω.AevalCondition o β₂ := mapOneMapZeroGt (i'.restrictScalars k) hβ
  have hB : ∀ (D : Derivation E K₂ K₂) j, ∑ a, lam j a • ω.value a o β₂ D = 0 := fun D j =>
    lamEqZero_8 i' (lam j) (h1 · j) D
  have hint : ∀ {o : Fin (r + 1)} {x : Fin (r + 1) → K₂}, ω.AevalCondition o x → Interior ω.Λ x :=
    fun h => ⟨_, h.1, by rw [h.2.1]; exact one_ne_zero⟩
  obtain ⟨hPointExistsPoint, hAddLeZ⟩ := LogForms.Point.existsPoint (ω := ω) hρ hζ₂.2.2 (hint hζ₂)
  obtain ⟨PB, logHeightInProof_8⟩ := LogForms.Point.existsPoint (ω := ω) hρ hOneBound_49.2.2 (hint hOneBound_49)
  obtain ⟨j₀, l₀, hNeInProof⟩ := G.complete K₂ hPointExistsPoint PB ζ₂ β₂ hAddLeZ logHeightInProof_8
  set lv : Fin (r + 1) → K₂ := fun l => aeval (Sum.elim ζ₂ β₂) (G.law j₀ l)
  have hsub : ((G.group K₂).sub hPointExistsPoint PB).SrcCompatAevalIffTgtData lv := G.sound K₂ hPointExistsPoint PB ζ₂ β₂ hAddLeZ logHeightInProof_8 j₀ l₀ hNeInProof
  obtain ⟨o', hHoInterior, ho'⟩ := hsub.interiorInProof
  set z' : Fin (r + 1) → K₂ := (lv o')⁻¹ • lv
  have hGroupEqSmul : ((G.group K₂).sub hPointExistsPoint PB).SrcCompatAevalIffTgtData z' := hsub.smul (inv_ne_zero ho')
  have hHoIdentity : ω.AevalCondition o' z' := ⟨hHoInterior, by simp [z', ho'], hGroupEqSmul.aevalIffEval hρ⟩
  have hinv : ∀ (D : Derivation E K₂ K₂) a, ω.value a o' z' D = ω.value a finiteIndexInProof_14 ζ₂ D - ω.value a o β₂ D :=
    fun D a => G.invariant K₂ hPointExistsPoint PB ζ₂ β₂ z' finiteIndexInProof_14 o o' hAddLeZ logHeightInProof_8 hGroupEqSmul hζ₂ hOneBound_49 hHoIdentity a (D.restrictScalars k)
  have valueInProof_5 : ∀ j a, ω.value a o' z' (D' j) = -algebraMap E K₂ (e j a) := by
    intro j a
    have hvImpl := valueEqAlgebraMap (ω := ω) (i'.restrictScalars k) a o β (arithmeticInProof_15 j) (D' j) (fun l => fIdentityArithmetic_2 j (β l))
    rw [hDj] at hvImpl
    rw [hinv, show ω.value a o β₂ (D' j) = _ from hvImpl.trans (i'.commutes _)]
    simp [LogForms.value, ζ₂, hValueNonneg_52]
  let PrimrecConstCondition : Matrix (Fin m) (Fin (r + 1)) K₂ := fun j l => D' j (z' l)
  obtain ⟨m', ev, σ, hInvAnti, hδ, hDInProof_6⟩ :=
    FiniteOfAlgebraicIndependentOreTheory.coeffConditionMemSubmodule (LinearMap.range (Matrix.vecMulLinear PrimrecConstCondition))
  choose α hα using fun s => LinearMap.mem_range.1 (hInvAnti s)
  let D'' : Fin m' → Derivation E K₂ K₂ := fun s => ∑ j, α s j • D' j
  have hDIdentity_8 : ∀ s l, D'' s (z' l) = ev s l := by
    intro s l
    rw [← hα s, sumIdentity_9]
    rfl
  have hDIdentity_6 : ∀ s a, D'' s (i a) = 0 := by
    intro s a
    simp [D'', sumIdentity_9, hValueNonneg_52]
  have hinj : Function.Injective (eval₂Hom (i : K₀ →+* K₂) fun s => z' (σ s)) :=
    injectiveEval_3 i _ D'' hDIdentity_6 fun s s' => by rw [hDIdentity_8]; exact hδ s s'
  have hσ : ∀ α : Fin m → K₂, (∀ s, ∑ j, α j * D' j (z' (σ s)) = 0) → ∀ l, ∑ j, α j * D' j (z' l) = 0 := by
    intro α hs l
    have h5 := hDInProof_6 (Matrix.vecMulLinear PrimrecConstCondition α) ⟨α, rfl⟩
    have h0 : ∀ s, Matrix.vecMulLinear PrimrecConstCondition α (σ s) = 0 := hs
    simp only [h0, zero_smul, Finset.sum_const_zero] at h5
    exact congrFun h5 l
  choose A B hAB using rangeIdentity_14 e lam hLamEqZero o' z' σ D'
    (fun D h l => hspImpl K₂ o' z' hHoIdentity (D.restrictScalars k) h l) valueInProof_5 hσ
  refine ⟨K₂, inferInstance, inferInstance, inferInstance, inferInstance, i, β₂, z', o', j₀, m', σ,
    A, B, hOneBound_49, hHoIdentity, hB, ho', fun l => ?_, hinj, fun D l => hAB l D⟩
  show (lv o')⁻¹ * lv l * lv o' = lv l
  rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ ho', one_mul]

end Corollaries.LogCotangent.CorollariesLogCotangentCondition_12
