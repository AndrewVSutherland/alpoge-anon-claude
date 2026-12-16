import P.SiegelModularVarieties.ArithmeticSubgroupGrowth.ProveClosedDistanceConstraints
set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas.G
open Matrix Complex Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof zilberPinkHeightsIdentity SubMatrixLowRelEqCases)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def submonoidClosure {G : Type} [Group G] (σ σ' : G →* submoduleAddSubmonoid g) (A : Set G) (y : DerivationConstLinOrdCases g ℤ) : Set (DerivationConstLinOrdCases g ℤ) :=
  (fun γ => kroneckerMapCast_2 (σ γ) * y * kroneckerMapCast_2 (σ' γ)⁻¹) '' (Submonoid.closure A : Set G)
theorem mulMemSubmonoidClosure {G : Type} [Group G] {σ σ' : G →* submoduleAddSubmonoid g} {A : Set G} {y : DerivationConstLinOrdCases g ℤ} {γ : G}
    (h : γ ∈ Submonoid.closure A) : ∀ z ∈ submonoidClosure σ σ' A y, kroneckerMapCast_2 (σ γ) * z * kroneckerMapCast_2 (σ' γ)⁻¹ ∈ submonoidClosure σ σ' A y := by
  rintro _ ⟨δ, hδ, rfl⟩
  refine ⟨γ * δ, mul_mem h hδ, ?_⟩
  simp only [map_mul, _root_.mul_inv_rev, mulIdentity_89, mul_assoc]
theorem yMemSubmonoidClosure {G : Type} [Group G] {σ σ' : G →* submoduleAddSubmonoid g} {A : Set G} {y : DerivationConstLinOrdCases g ℤ} : y ∈ submonoidClosure σ σ' A y :=
  ⟨1, one_mem _, by simp [oneIdentity_74]⟩
theorem bLePow_2 {B : ℝ} (hB : 2 ≤ B) (c : ℕ) : B ≤ B ^ (c + 1) := le_self_pow₀ (by linarith) (by omega)

theorem rangeInclusion (aevalEqSpan : SubmonoidCondition) (cg : LieLinearIndependentCondition) (g : ℕ) : ∃ c : ℕ, ∀ (G : Type) [Group G] (σ σ' : G →* submoduleAddSubmonoid g) (A : Set G)
    (y : DerivationConstLinOrdCases g ℤ) (B : ℝ) (𝔥 : Lie g) τ N v, 2 ≤ B → Bd B y → submoduleInProof_7 σ A B → submoduleInProof_7 σ' A B → SubSubmoduleCondition 𝔥 τ → AddSubmonoidFormIsHomogeneousData 𝔥 N v →
    (N : ℝ) ≤ B → Stab (Dd (ofRealIdentity τ) (ofRealIdentity τ)) (submonoidClosure σ σ' A y) → (∀ z ∈ submoduleInProof_67 (submonoidClosure σ σ' A y), z * spanInsert v = spanInsert v * z) ∨
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l, (∀ z ∈ submonoidClosure σ σ' A y, Dv l (z * v - v * z)) → l ∣ m := by
  obtain ⟨c₁, aevalEqSpan⟩ := aevalEqSpan g
  obtain ⟨c₂, cg⟩ := cg g
  refine ⟨(c₁ * (c₁ + 1) + 1) * c₂, fun G _ σ σ' A y B 𝔥 τ N v hB hy s s' hn hp hN st => ?_⟩
  obtain ⟨b, n, w, -, hw, li, sp⟩ := aevalEqSpan G σ σ' A y B hB hy fun a ha => ⟨(s a ha).1, (s a ha).2, s' a ha⟩
  have sub : (Set.range fun i => kroneckerMapCast_2 (σ (w i)) * y * kroneckerMapCast_2 (σ' (w i))⁻¹) ⊆ submonoidClosure σ σ' A y := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨L, -, h1, h2⟩ := hw i
    exact ⟨w i, h2 ▸ list_prod_mem fun a ha => Submonoid.subset_closure (h1 a ha), rfl⟩
  have e : submoduleInProof_67 (Set.range fun i => kroneckerMapCast_2 (σ (w i)) * y * kroneckerMapCast_2 (σ' (w i))⁻¹) = submoduleInProof_67 (submonoidClosure σ σ' A y) :=
    le_antisymm (Submodule.span_mono (Set.image_mono sub))
      (uMembership_2 LinearMap.id _ (by rintro _ ⟨γ, h, rfl⟩; exact sp γ h))
  have := cg 𝔥 τ N v n _ (B ^ (c₁ * (c₁ + 1) + 1)) hn hp (hB.trans (bLePow_2 hB _)) (hN.trans (bLePow_2 hB _))
    (fun i => xLePow (b c₁ _ (hw i)).1 (by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega))) li
    (by unfold Stab; rwa [e])
  rw [e, ← pow_mul] at this
  exact this.imp_right fun ⟨m, h1, h2, h3⟩ => ⟨m, h1, h2, fun l hl => h3 l fun i => hl _ (sub ⟨i, rfl⟩)⟩

theorem mulIdentity_764 (γ : submoduleAddSubmonoid g) (x : matrixSymplecticGroup g ℝ) : kroneckerMapCast (castMatrixMatrix ℝ γ x) = spanInsert (kroneckerMapCast_2 γ) * kroneckerMapCast x * spanInsert (kroneckerMapCast_2 γ⁻¹) := by
  rw [spanInsertIdentity_4, mul_assoc, spanInsertEqOne_2, mul_one]
theorem castInProof_28 {x : matrixSymplecticGroup g ℤ} (h : SubringIsHomogeneousOneData x) : SubringIsHomogeneousOneData (x.map (Int.cast : ℤ → ℝ)) := by
  have h := congrArg (Int.castRingHom ℝ).mapMatrix h
  have hJImpl : (Int.castRingHom ℝ).mapMatrix (J (Fin g) ℤ) = J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [map_add, map_mul, map_mul, hJImpl, map_zero] at h
  exact h
theorem mulIdentity_198 {G : Type} [Group G] (σ : G →* submoduleAddSubmonoid g) (γ T : G) :
    kroneckerMapCast_2 (σ γ) * kroneckerMapCast ((σ T).1 - 1) * kroneckerMapCast_2 (σ γ)⁻¹ = kroneckerMapCast ((σ (γ * T * γ⁻¹)).1 - 1) := by
  rw [mulIdentity_179, mul_sub, sub_mul, mul_one, mulEqOne_28, map_mul, map_mul, map_inv]; rfl
theorem castIdentity_4 (γ : submoduleAddSubmonoid g) : (γ.1 - 1).map (Int.cast : ℤ → ℝ) = castMatrix ℝ γ - 1 := by
  have := map_sub (Int.castRingHom ℝ).mapMatrix γ.1 1
  rw [map_one] at this; exact this

theorem rangeInclusionGen : CoefficientNormFamCondition := fun l1 _ aevalEqSpan t3Impl cg g => by
  obtain ⟨c, rr⟩ := rangeInclusion aevalEqSpan cg g
  obtain ⟨_, -, t3Impl⟩ := t3Impl g
  refine ⟨c, fun G _ ρ 𝒯 A B T 𝔥 N v F gen hB sh hT h1 h2 h3 s hs hn hp hN => ?_⟩
  have top : ∀ γ, γ ∈ Submonoid.closure A := fun γ => gen ▸ Submonoid.mem_top γ
  set Λ := submonoidClosure (ρ false) (ρ false) A (kroneckerMapCast ((ρ false T).1 - 1))
  have hU : ∀ γ, ∀ x ∈ (submoduleInProof_67 Λ).comap (matrixInProof_14 ℝ), castMatrixMatrix ℝ (ρ false γ) x ∈ (submoduleInProof_67 Λ).comap (matrixInProof_14 ℝ) := fun γ x hx => by
    change kroneckerMapCast (_ : matrixSymplecticGroup g ℝ) ∈ submoduleInProof_67 Λ
    rw [mulIdentity_764]; exact spanInsertMemSubmodule_2 (mulMemSubmonoidClosure (top γ)) _ hx
  refine (rr G _ _ A _ B 𝔥 _ N v hB hT sh sh hn hp hN (uMembership_2 _ _ fun z hz => ?_)).imp
    (fun h => ⟨_, castInProof_28 h3, fun γ => ?_, fun e => h1 ?_⟩) fun ⟨m, m1, prodEqMul, maxLeMaxRightMap⟩ => ⟨m, m1, prodEqMul, fun l hl => maxLeMaxRightMap l ?_⟩
  · obtain ⟨Z, z1Impl, z2Impl⟩ := F.split false
    have m := spanInsertMemSubmodule hz
    obtain ⟨γ, -, rfl⟩ := hz
    simp only [mulIdentity_198, spanInsertCast, castIdentity_4] at m ⊢
    have := z2Impl _ hU s hs _ m
    have e := z1Impl (γ * T * γ⁻¹)
    have e' := castMatrixEqOne_2 (R := ℝ) (ρ false (γ * T * γ⁻¹))
    rw [mulIdentity_55, ← mulIdentity_279]
    change kroneckerMapCast (_ : matrixSymplecticGroup g ℝ) ∈ submoduleInProof_67 Λ at this
    convert this using 2
    unfold castMatrixMatrix at e
    generalize castMatrix ℝ (ρ false (γ * T * γ⁻¹))⁻¹ = b at *
    generalize castMatrix ℝ (ρ false (γ * T * γ⁻¹)) = a at *
    linear_combination (norm := noncomm_ring) a * Z * e' - e * a
  · refine (t3Impl 𝔥 _ N v hn hp).2.2.2.1 _ (sub_eq_zero.2 (h _ (hU γ _ ?_)))
    change kroneckerMapCast (_ : matrixSymplecticGroup g ℝ) ∈ submoduleInProof_67 Λ
    rw [← spanInsertCast]; exact spanInsertMemSubmodule yMemSubmonoidClosure
  · have a3 := ((l1 g).1 _ hn.1).2.2.1
    have k := castInProof_28 h3
    have h2' := congrArg (Int.castRingHom ℝ).mapMatrix h2
    rw [map_mul, map_zero] at h2'
    have h0 : ((ρ false T).1 - 1).map (Int.cast : ℤ → ℝ) = 0 := by
      change Matrix.map _ (Int.cast : ℤ → ℝ) * Matrix.map _ (Int.cast : ℤ → ℝ) = 0 at h2'
      generalize ((ρ false T).1 - 1).map (Int.cast : ℤ → ℝ) = x at *
      by_contra h0
      have := tracePos a3 PosDef.one (y := xᵀ) (by rwa [Ne, transpose_eq_zero])
      have z : xᵀ * matrixInProof_17 (s false) * xᵀᵀ * 1 = 0 := by
        unfold SubringIsHomogeneousOneData at k
        rw [transpose_transpose, matrixInProof_17]
        linear_combination (norm := noncomm_ring) J (Fin g) ℝ * e * x + J (Fin g) ℝ * ofRealIdentity (s false) * h2'
          - k * ofRealIdentity (s false) * x
      rw [z] at this; simp at this
    refine Subtype.ext (sub_eq_zero.1 ?_)
    ext i j
    exact Int.cast_eq_zero.1 (congrFun (congrFun h0 i) j)
  · rintro _ ⟨γ, -, rfl⟩
    simpa only [mulIdentity_198] using hl γ

def subgroupInProof_35 (l : ℕ) (v : DerivationConstLinOrdCases g ℤ) : Subgroup (submoduleAddSubmonoid g) where
  carrier := {δ | Dv l (kroneckerMapCast_2 δ * v - v * kroneckerMapCast_2 δ)}
  one_mem' := fun a b => by simp [oneIdentity_74]
  mul_mem' {a b} ha hb := by
    change Dv l _
    convert matrixNegRight (matrixMulApply_2 (kroneckerMapCast_2 a) hb) (matrixMulApply ha (kroneckerMapCast_2 b)) using 1
    rw [mulIdentity_89]; noncomm_ring
  inv_mem' {a} ha := by
    change Dv l _
    convert negRightCoreCondition (matrixMulApply (matrixMulApply_2 (kroneckerMapCast_2 a⁻¹) ha) (kroneckerMapCast_2 a⁻¹)) using 1
    linear_combination (norm := noncomm_ring) mulEqOne_30 a * v * kroneckerMapCast_2 a⁻¹ - kroneckerMapCast_2 a⁻¹ * v * mulEqOne_61 a

section
variable {G : Type} [Group G] (ρ : Bool → G →* submoduleAddSubmonoid g) (A : Set G)
def aevalIdentity_36 : Set (submoduleAddSubmonoid g × submoduleAddSubmonoid g) := {p | ∃ j, ∃ a ∈ A, (ρ j a, ρ false a) = p}
def submonoidClosureMonoidHom : Set (DerivationConstLinOrdCases g ℤ) := submonoidClosure (MonoidHom.fst (submoduleAddSubmonoid g) (submoduleAddSubmonoid g)) (MonoidHom.snd _ _) (aevalIdentity_36 ρ A) 1
variable {ρ A}
theorem mulMembership_9 (gen : Submonoid.closure A = ⊤) (j : Bool) (γ : G) :
    ∀ y ∈ submonoidClosureMonoidHom ρ A, kroneckerMapCast_2 (ρ j γ) * y * kroneckerMapCast_2 (ρ false γ)⁻¹ ∈ submonoidClosureMonoidHom ρ A := by
  have : Submonoid.closure A ≤ (Submonoid.closure (aevalIdentity_36 ρ A)).comap ((ρ j).prod (ρ false)) :=
    Submonoid.closure_le.2 fun a ha => Submonoid.subset_closure ⟨j, a, ha, rfl⟩
  have h : (ρ j γ, ρ false γ) ∈ Submonoid.closure (aevalIdentity_36 ρ A) := this (gen ▸ Submonoid.mem_top γ)
  have := mulMemSubmonoidClosure (σ := MonoidHom.fst (submoduleAddSubmonoid g) (submoduleAddSubmonoid g)) (σ' := MonoidHom.snd _ _) (y := 1) h
  simp only [MonoidHom.coe_fst, MonoidHom.coe_snd] at this
  exact this
theorem submonoidClosureInductionLeftMem {P : DerivationConstLinOrdCases g ℤ → Prop} (h1 : P 1)
    (h : ∀ j a, ∀ y ∈ submonoidClosureMonoidHom ρ A, P y → P (kroneckerMapCast_2 (ρ j a) * y * kroneckerMapCast_2 (ρ false a)⁻¹)) : ∀ y ∈ submonoidClosureMonoidHom ρ A, P y := by
  rintro _ ⟨p, hp, rfl⟩
  induction hp using Submonoid.closure_induction_left with
  | one => simpa only [map_one, inv_one, oneIdentity_74, mul_one] using h1
  | mul_left x hx p hp ih =>
    obtain ⟨j, a, -, rfl⟩ := hx
    have := h j a _ ⟨p, hp, rfl⟩ ih
    simp only [MonoidHom.coe_fst, MonoidHom.coe_snd, Prod.fst_mul, Prod.snd_mul, _root_.mul_inv_rev, mulIdentity_89,
      mul_assoc] at this ⊢
    exact this
theorem commuteInProof_13 {l : ℕ} {v v' : DerivationConstLinOrdCases g ℤ}
    (hl : ∀ γ, Dv l (kroneckerMapCast_2 (ρ true γ * (ρ false γ)⁻¹) * v - v' * kroneckerMapCast_2 (ρ true γ * (ρ false γ)⁻¹))) :
    ∀ y ∈ submonoidClosureMonoidHom ρ A, Dv l (y * v - v * y) := by
  have h1 := hl 1
  simp only [map_one, inv_one, mul_one, oneIdentity_74, one_mul] at h1
  have d : ∀ j γ, ρ j γ * (ρ false γ)⁻¹ ∈ subgroupInProof_35 l v := by
    rintro (_ | _) γ
    · rw [mul_inv_cancel]; exact one_mem _
    · have := subEqEval_2 (hl γ) (matrixMulApply h1 (kroneckerMapCast_2 (ρ true γ * (ρ false γ)⁻¹)))
      rw [sub_mul, sub_sub, add_sub_cancel] at this
      exact this
  have k := submonoidClosureInductionLeftMem (ρ := ρ) (A := A) (P := fun y => ∃ δ, y = kroneckerMapCast_2 δ ∧ ∀ α, ρ false α * δ * (ρ false α)⁻¹ ∈ subgroupInProof_35 l v)
    ⟨1, oneIdentity_74.symm, fun α => by rw [mul_one, mul_inv_cancel]; exact one_mem _⟩ (by
      rintro j a _ - ⟨δ, rfl, ih⟩
      refine ⟨ρ j a * δ * (ρ false a)⁻¹, by rw [mulIdentity_89, mulIdentity_89], fun α => ?_⟩
      have e : ρ false α * (ρ j a * δ * (ρ false a)⁻¹) * (ρ false α)⁻¹ = (ρ j α * (ρ false α)⁻¹)⁻¹ *
          (ρ j (α * a) * (ρ false (α * a))⁻¹) * (ρ false (α * a) * δ * (ρ false (α * a))⁻¹) := by
        simp only [map_mul]; group
      rw [e]
      exact mul_mem (mul_mem (inv_mem (d j α)) (d j (α * a))) (ih (α * a)))
  intro y hy
  obtain ⟨δ, rfl, h⟩ := k y hy
  have := h 1
  rw [map_one, inv_one, mul_one, one_mul] at this
  exact this
end

theorem residueIffSub : CoefficientNormFamCondition_2 := fun l1 _ aevalEqSpan t3Impl cg traceEqZero g => by
  obtain ⟨c, rr⟩ := rangeInclusion aevalEqSpan cg g
  obtain ⟨_, -, t3Impl⟩ := t3Impl g
  refine ⟨c, fun G _ ρ 𝒯 A B b 𝔥 N v F gen hB sh hb s hs hn hp hN ne => ?_⟩
  have st := mulMembership_9 (ρ := ρ) gen
  have constantCoeffEqAdd : Stab (Dd (ofRealIdentity b) (ofRealIdentity b)) (submonoidClosureMonoidHom ρ A) := uMembership_2 _ _ (submonoidClosureInductionLeftMem
    (by rw [spanInsertEqOne, mulIdentity_55, mul_one, one_mul, sub_self]; exact zero_mem _)
    fun j a y hy ih => ((traceEqZero g).2 G ρ 𝒯 F).2 false j _ (st j) _ hb y hy ih a)
  have ssImpl : Stab (Dd (ofRealIdentity (s false)) (ofRealIdentity (s false))) (submonoidClosureMonoidHom ρ A) := fun y hy => by
    have := add_mem (F.key false false _ (st false) s hs _ hb y hy) (constantCoeffEqAdd y hy)
    rwa [subIdentity_12, LinearMap.sub_apply, sub_add_cancel] at this
  have s1 : submoduleInProof_7 (MonoidHom.fst (submoduleAddSubmonoid g) (submoduleAddSubmonoid g)) (aevalIdentity_36 ρ A) B := by
    rintro _ ⟨j, a, ha, rfl⟩; simpa only [MonoidHom.coe_fst] using sh j a ha
  have s2 : submoduleInProof_7 (MonoidHom.snd (submoduleAddSubmonoid g) (submoduleAddSubmonoid g)) (aevalIdentity_36 ρ A) B := by
    rintro _ ⟨j, a, ha, rfl⟩; simpa only [MonoidHom.coe_snd] using sh false a ha
  refine (rr _ _ _ _ 1 B 𝔥 _ N v hB (xLePow matrixInProof_122 (by linarith)) s1 s2 hn hp hN ssImpl).imp
    (fun h => ⟨ofRealIdentity (s true) - ofRealIdentity (s false), transposeSubLinearCombination ((l1 g).1 _ (F.mem s hs _)).2.1 ((l1 g).1 _ hn.1).2.1,
      fun γ => ?_, fun e => ne (subEqZeroIsUnitEq l1 (F.mem s hs _) hn.1 ?_)⟩)
    fun ⟨m, m1, prodEqMul, maxLeMaxRightMap⟩ => ⟨m, m1, prodEqMul, fun l v' hl => maxLeMaxRightMap l (commuteInProof_13 hl)⟩
  · refine (t3Impl 𝔥 _ N v hn hp).2.2.2.1 _ (sub_eq_zero.2 (h _ ?_))
    rw [mulIdentity_764]
    refine spanInsertMemSubmodule_2 (st false γ) _ ?_
    have := F.key false true _ (st true) s hs _ hb _ (spanInsertMemSubmodule yMemSubmonoidClosure)
    rwa [spanInsertEqOne, mulIdentity_55, mul_one, one_mul, ← subIdentity_36, sub_sub_sub_cancel_right] at this
  · linear_combination (norm := noncomm_ring) e

end SiegelModularVarieties.GaloisOrbitLemmas.G
