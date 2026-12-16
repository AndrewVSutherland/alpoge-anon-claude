import P.SiegelModularVarieties.ArithmeticSubgroupGrowth.AbsOneTrace

set_option autoImplicit false
noncomputable section
namespace PureShimura.MonodromyBounds.Ab
open Matrix PureShimura.L PureShimura.Dt PureShimura.H
open PureShimura.TorCondition (castInProof arithmeticActionIdentity arithmeticActionEqEval submoduleBound)
open PureShimura.AdelicGaloisAction (matrixInProof_96)
open PureShimura.AdelicGaloisAction.FiniteDimensionalMatrixCondition (submoduleIffMul matrixSumApplyEq)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd SubGenBotBotMemCases)
open SiegelModularVarieties.GaloisOrbitLemmas.G (xLePow matrixInProof_122)
variable {D : Dt} {G : Type} [Group G] {ρ : Bool → G →* D.subMembership 3} {𝒯 : Set (Bool → MatrixMvPolynomialCondition D.n ℝ)} {A : Set G}

def primrecGtUnpair_2 (R : Type) [CommRing R] : D.subMembership 3 →* FlipCondition D.n R :=
  (Int.castRingHom R).mapMatrix.toMonoidHom.comp ((Units.coeHom _).comp (D.subMembership 3).subtype)
def subgroupInProof_35 {R : Type} [CommRing R] (v : FlipCondition D.n R) : Subgroup (D.subMembership 3) where
  carrier := {δ | Commute (primrecGtUnpair_2 R δ) v}
  one_mem' := by change Commute _ _; rw [map_one]; exact Commute.one_left v
  mul_mem' a b := by change Commute _ _; rw [map_mul]; exact Commute.mul_left a b
  inv_mem' {a} h := Commute.units_inv_left (u := (primrecGtUnpair_2 R).toHomUnits a) h
theorem integrableGtNorm (γ : D.subMembership 3) : spanInsert γ⁻¹.1.1 * spanInsert γ.1.1 = 1 := (idealIdentityIdentity γ.1).2
theorem auxTerm (γ : D.subMembership 3) : spanInsert γ.1.1 * spanInsert γ⁻¹.1.1 = 1 := (idealIdentityIdentity γ.1).1
theorem arithmeticActionEqX (γ : D.subMembership 3) (x : MatrixMvPolynomialCondition D.n ℝ) : arithmeticAction γ.1 (arithmeticAction γ⁻¹.1 x) = x :=
  (arithmeticActionIdentity _ _ _).symm.trans ((congrArg (arithmeticAction · x) (mul_inv_cancel γ.1)).trans (arithmeticActionEqEval x))
theorem spanInsertIdentity_5 (a : MatrixMvPolynomialCondition D.n ℤ) : spanInsert (ad D.L ℤ a) = ad D.L ℝ (isAdicCompleteIdeal (zeroLocusGt a)) := by
  rw [matrixIdentity_12, matrixSumApplyEq]; exact Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
theorem bLePow_2 {B : ℝ} (hB : 2 ≤ B) (c : ℕ) : B ≤ B ^ (c + 1) := le_self_pow₀ (by linarith) (by omega)
section
variable (lv : F.CanonicalHeightsImpl)
include lv
theorem subgroupEquiv_2 (γ : D.subMembership 3) : ArithmeticActionCondition_2 D.L D.y₀ γ.1 := (((lv D 3).1 _).1 γ.2).1
theorem arithmeticActionEqSpanInsert (γ : D.subMembership 3) (x : MatrixMvPolynomialCondition D.n ℝ) : ad D.L ℝ (arithmeticAction γ.1 x) = spanInsert γ.1.1 * ad D.L ℝ x * spanInsert γ⁻¹.1.1 := idealIdentityIdentity_5 (subgroupEquiv_2 lv γ) x
theorem spanInsertIdentity_2 (γ δ : D.subMembership 3) (a b : MatrixMvPolynomialCondition D.n ℝ) (y : FlipCondition D.n ℤ) :
    spanInsert γ.1.1 * Dd (arithmeticAction γ⁻¹.1 a) (arithmeticAction δ⁻¹.1 b) (spanInsert y) * spanInsert δ⁻¹.1.1 = Dd a b (spanInsert (γ.1.1 * y * δ⁻¹.1.1)) := by
  rw [mulIdentity_55, mulIdentity_55, arithmeticActionEqSpanInsert lv, arithmeticActionEqSpanInsert lv, inv_inv, inv_inv, spanInsertIdentity, spanInsertIdentity]
  linear_combination (norm := noncomm_ring) auxTerm γ * ad D.L ℝ a * spanInsert γ.1.1 * spanInsert y * spanInsert δ⁻¹.1.1 -
    spanInsert γ.1.1 * spanInsert y * spanInsert δ⁻¹.1.1 * ad D.L ℝ b * auxTerm δ
theorem proveClosedDistanceConstraints_2 (F : FamImpl ρ 𝒯) {i j Λ} (h : IsAlgebraicInlIdentityCondition (ρ j) (ρ i) Λ) {τ} (m : τ ∈ 𝒯) {y} (hy : y ∈ Λ) (e : Dd (τ j) (τ i) (spanInsert y) ∈ submoduleInProof_67 Λ)
    (γ : G) : Dd (τ j) (τ i) (spanInsert ((ρ j γ).1.1 * y * (ρ i γ)⁻¹.1.1)) ∈ submoduleInProof_67 Λ := by
  have k := add_mem (F.key i j Λ h _ ((F.mem τ m).2 γ⁻¹) τ m _ (spanInsertMemSubmodule hy)) e
  rw [subIdentity_12, map_inv, map_inv] at k
  exact spanInsertIdentity_2 lv (ρ j γ) (ρ i γ) _ _ y ▸ spanInsertMemSubmodule_2 (h γ) _ k
theorem subMemSubmodule_11 (F : FamImpl ρ 𝒯) {W : CoeffConstantZeroCondition D.n} (h : ∀ γ, ∀ a ∈ W, algebraMapIffMul (ρ false γ).1 *ᵥ a ∈ W) {t t'} (ht : t ∈ 𝒯) (ht' : t' ∈ 𝒯)
    {x} (m : x ∈ submoduleInProof_2 W) : ad D.L ℝ (t false - t' false) *ᵥ x ∈ submoduleInProof_2 W := by
  obtain ⟨k, z, idealEqTop, sp⟩ := TorCondition.submoduleBound_45 W
  have i : IsAlgebraicInlIdentityCondition (ρ false) (ρ false) (ad D.L ℤ '' {a | zeroLocusGt a ∈ W}) := by
    rintro γ _ ⟨a, q, rfl⟩
    exact ⟨(ρ false γ).1.1 *ᵥ a, show zeroLocusGt _ ∈ W by rw [castInProof]; exact h γ _ q, idealIdentityIdentity_5 (R := ℤ) (subgroupEquiv_2 lv _) a⟩
  obtain ⟨u, hu, e⟩ := uMembership_2 LinearMap.id ((submoduleInProof_2 W).map (matrixInProof_14 D.L ℝ))
    (by rintro _ ⟨a, q, rfl⟩; exact ⟨_, submoduleMembership q, (spanInsertIdentity_5 a).symm⟩) _ (F.key false false _ i t ht t' ht' (matrixInProof_14 D.L ℝ x)
      (Submodule.mem_comap.1 (Submodule.span_le.2 (by
        rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span ⟨_, ⟨z i, idealEqTop i, rfl⟩, spanInsertIdentity_5 _⟩) (sp m))))
  exact injectiveLieAlgebra D.mem (e.trans (mulIdentity_3 _ x).symm) ▸ hu
end

def submonoidClosure (σ σ' : G →* D.subMembership 3) (A : Set G) (y : FlipCondition D.n ℤ) : Set (FlipCondition D.n ℤ) :=
  (fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1) '' (Submonoid.closure A : Set G)
theorem mulMemSubmonoidClosure {σ σ' : G →* D.subMembership 3} {y : FlipCondition D.n ℤ} {γ : G} (h : γ ∈ Submonoid.closure A) :
    ∀ z ∈ submonoidClosure σ σ' A y, (σ γ).1.1 * z * (σ' γ)⁻¹.1.1 ∈ submonoidClosure σ σ' A y := by
  rintro _ ⟨δ, hδ, rfl⟩
  refine ⟨γ * δ, mul_mem h hδ, ?_⟩
  simp only [map_mul, _root_.mul_inv_rev, Subgroup.coe_mul, Units.val_mul, mul_assoc]
theorem yMemSubmonoidClosure {σ σ' : G →* D.subMembership 3} {y : FlipCondition D.n ℤ} : y ∈ submonoidClosure σ σ' A y := ⟨1, one_mem _, by simp⟩
theorem linearIndependentMemSubmodule {n c : ℕ} {w : Fin n → G} {o : G → FlipCondition D.n ℤ} (hw : ∀ i, SubGenBotBotMemCases A c (w i))
    (sp : ∀ γ ∈ Submonoid.closure A, spanInsert (o γ) ∈ submoduleInProof_67 (Set.range (o ∘ w))) :
    Set.range (o ∘ w) ⊆ o '' Submonoid.closure A ∧ submoduleInProof_67 (Set.range (o ∘ w)) = submoduleInProof_67 (o '' Submonoid.closure A) :=
  have sub : Set.range (o ∘ w) ⊆ o '' Submonoid.closure A := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨L, -, h1, h2⟩ := hw i
    exact ⟨w i, h2 ▸ list_prod_mem fun a ha => Submonoid.subset_closure (h1 a ha), rfl⟩
  ⟨sub, le_antisymm (Submodule.span_mono (Set.image_mono sub))
    (uMembership_2 LinearMap.id _ (by rintro _ ⟨γ, h, rfl⟩; exact sp γ h))⟩
theorem lDvdM_3 (aevalEqSpan : SubmonoidCondition) (cg : LieLinearIndependentCondition) (D : Dt) : ∃ c : ℕ, ∀ (G : Type) [Group G] (σ σ' : G →* D.subMembership 3) (A : Set G) y (B : ℝ) U τ N v,
    2 ≤ B → Bd B y → submoduleInProof_7 σ A B → submoduleInProof_7 σ' A B → D.SubSubmoduleCondition U τ → D.AddSubmonoidFormIsHomogeneousData U N v → (N : ℝ) ≤ B → Stab (Dd τ τ) (submonoidClosure σ σ' A y) →
      (∀ z ∈ submoduleInProof_67 (submonoidClosure σ σ' A y), Commute z (spanInsert v)) ∨
        ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l, (∀ z ∈ submonoidClosure σ σ' A y, Commute (fractionRingAlgebraMap l z) (fractionRingAlgebraMap l v)) → l ∣ m := by
  obtain ⟨c₁, aevalEqSpan⟩ := aevalEqSpan D
  obtain ⟨c₂, cg⟩ := cg D
  refine ⟨(c₁ * (c₁ + 1) + 1) * c₂, fun G _ σ σ' A y B U τ N v hB hy s s' hn hp hN st => ?_⟩
  obtain ⟨b, n, w, -, hw, li, sp⟩ := aevalEqSpan G σ σ' A y B hB hy s s'
  obtain ⟨sub, e⟩ := linearIndependentMemSubmodule hw sp
  have := cg U τ N v n ((fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1) ∘ w) (B ^ (c₁ * (c₁ + 1) + 1)) hn hp (hB.trans (bLePow_2 hB _))
    (hN.trans (bLePow_2 hB _)) (fun i => xLePow (b c₁ _ (hw i)).1 (by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega))) li (by unfold Stab; rwa [e])
  rw [e, ← pow_mul] at this
  exact this.imp_right fun ⟨m, h1, h2, h3⟩ => ⟨m, h1, h2, fun l hl => h3 l fun i => hl _ (sub ⟨i, rfl⟩)⟩

variable (ρ A) in
def aevalIdentity_36 : Set (D.subMembership 3 × D.subMembership 3) := {p | ∃ j, ∃ a ∈ A, (ρ j a, ρ false a) = p}
variable (ρ A) in
def submonoidClosureMonoidHom : Set (FlipCondition D.n ℤ) := submonoidClosure (MonoidHom.fst _ _) (MonoidHom.snd _ _) (aevalIdentity_36 ρ A) 1
theorem mulMembership_9 (gen : Submonoid.closure A = ⊤) (j : Bool) : IsAlgebraicInlIdentityCondition (ρ j) (ρ false) (submonoidClosureMonoidHom ρ A) := fun γ =>
  have : Submonoid.closure A ≤ (Submonoid.closure (aevalIdentity_36 ρ A)).comap ((ρ j).prod (ρ false)) :=
    Submonoid.closure_le.2 fun a ha => Submonoid.subset_closure ⟨j, a, ha, rfl⟩
  mulMemSubmonoidClosure (σ := MonoidHom.fst _ _) (σ' := MonoidHom.snd _ _) (γ := (ρ j γ, ρ false γ)) (this (gen ▸ Submonoid.mem_top γ))
theorem submonoidClosureInductionLeftMem {P : FlipCondition D.n ℤ → Prop} (h1 : P 1)
    (h : ∀ j a, ∀ y ∈ submonoidClosureMonoidHom ρ A, P y → P ((ρ j a).1.1 * y * (ρ false a)⁻¹.1.1)) : ∀ y ∈ submonoidClosureMonoidHom ρ A, P y := by
  rintro _ ⟨p, hp, rfl⟩
  induction hp using Submonoid.closure_induction_left with
  | one => simpa using h1
  | mul_left x hx p hp ih =>
    obtain ⟨j, a, -, rfl⟩ := hx
    have := h j a _ ⟨p, hp, rfl⟩ ih
    simp only [MonoidHom.coe_fst, MonoidHom.coe_snd, Prod.fst_mul, Prod.snd_mul, _root_.mul_inv_rev, Subgroup.coe_mul,
      Units.val_mul, mul_assoc] at this ⊢
    exact this
theorem commuteInProof_13 {l : ℕ} {v v' : FlipCondition D.n (ZMod l)} (hl : ∀ γ, primrecGtUnpair_2 _ (ρ true γ * (ρ false γ)⁻¹) * v = v' * primrecGtUnpair_2 _ (ρ true γ * (ρ false γ)⁻¹)) :
    ∀ y ∈ submonoidClosureMonoidHom ρ A, Commute (fractionRingAlgebraMap l y) v := by
  obtain rfl : v = v' := by simpa only [map_one, inv_one, mul_one, one_mul] using hl 1
  have d : ∀ j γ, ρ j γ * (ρ false γ)⁻¹ ∈ subgroupInProof_35 v := by
    rintro (_ | _) γ
    · rw [mul_inv_cancel]; exact one_mem _
    · exact hl γ
  have k := submonoidClosureInductionLeftMem (ρ := ρ) (A := A) (P := fun y => ∃ δ : D.subMembership 3, y = δ.1.1 ∧ ∀ α, ρ false α * δ * (ρ false α)⁻¹ ∈ subgroupInProof_35 v)
    ⟨1, rfl, fun α => by rw [mul_one, mul_inv_cancel]; exact one_mem _⟩ (by
      rintro j a _ - ⟨δ, rfl, ih⟩
      refine ⟨ρ j a * δ * (ρ false a)⁻¹, rfl, fun α => ?_⟩
      have e : ρ false α * (ρ j a * δ * (ρ false a)⁻¹) * (ρ false α)⁻¹ = (ρ j α * (ρ false α)⁻¹)⁻¹ *
          (ρ j (α * a) * (ρ false (α * a))⁻¹) * (ρ false (α * a) * δ * (ρ false (α * a))⁻¹) := by
        simp only [map_mul]; group
      rw [e]
      exact mul_mem (mul_mem (inv_mem (d j α)) (d j (α * a))) (ih (α * a)))
  intro y hy
  obtain ⟨δ, rfl, h⟩ := k y hy
  have := h 1
  rwa [map_one, inv_one, mul_one, one_mul] at this

theorem genMulMembership : CanonicalHeightsCoreCondition := fun lv eq un aevalEqSpan cg D => by
  obtain ⟨c, rr⟩ := lDvdM_3 aevalEqSpan cg D
  obtain ⟨e, eq⟩ := eq D
  refine ⟨c, fun G _ ρ 𝒯 A B F gen hB s hs U N v hn hp hN sh => ⟨fun hSubmoduleEqSubmoduleMatrix ⟨b, hb⟩ ne => ?_, fun T hT h1 => ?_⟩⟩
  · have st := mulMembership_9 (ρ := ρ) gen
    have constantCoeffEqAdd : Stab (Dd b b) (submonoidClosureMonoidHom ρ A) := uMembership_2 _ _ (submonoidClosureInductionLeftMem
      (by rw [spanInsertEqOne, mulIdentity_55, mul_one, one_mul, sub_self]; exact zero_mem _) fun j a y hy ih => proveClosedDistanceConstraints_2 lv F (st j) hb hy ih a)
    refine (rr _ _ _ (aevalIdentity_36 ρ A) 1 B U _ N v hB (xLePow matrixInProof_122 (by linarith)) (by rintro _ ⟨_ | _, a, h, rfl⟩; exacts [sh a h, hSubmoduleEqSubmoduleMatrix a h])
      (by rintro _ ⟨j, a, h, rfl⟩; exact sh a h) hn hp hN fun y hy => subIdentity_12 _ _ b b y ▸
        add_mem (F.key false false _ (st false) s hs _ hb y hy) (constantCoeffEqAdd y hy)).imp
      (fun h => ⟨s true - s false, fun γ => sub_eq_zero.2 (h _ ?_), fun k => ne (((eq _ hn.1).2 _ ((F.mem s hs).1 _)).1 (by
        rwa [mulVec_sub, valueEqZero_5, sub_zero] at k)).symm⟩) fun ⟨m, m1, prodEqMul, maxLeMaxRightMap⟩ => ⟨m, m1, prodEqMul, fun l v' hl => maxLeMaxRightMap l (commuteInProof_13 hl)⟩
    rw [arithmeticActionEqSpanInsert lv]
    refine spanInsertMemSubmodule_2 (st false γ) _ ?_
    have := F.key false true _ (st true) s hs _ hb _ (spanInsertMemSubmodule yMemSubmonoidClosure)
    rwa [spanInsertEqOne, mulIdentity_55, mul_one, one_mul, ← subIdentity, sub_sub_sub_cancel_right] at this
  · have top : ∀ γ, γ ∈ Submonoid.closure A := fun γ => gen ▸ Submonoid.mem_top γ
    have st : IsAlgebraicInlIdentityCondition (ρ false) (ρ false) (submonoidClosure (ρ false) (ρ false) A (ρ false T).1.1) := fun γ => mulMemSubmonoidClosure (top γ)
    have cjImpl : ∀ γ, (ρ false γ).1.1 * (ρ false T).1.1 * (ρ false γ)⁻¹.1.1 = (ρ false (γ * T * γ⁻¹)).1.1 := fun γ => by
      rw [map_mul, map_mul, map_inv]; rfl
    have ssImpl : Stab (Dd (s false) (s false)) (submonoidClosure (ρ false) (ρ false) A (ρ false T).1.1) := uMembership_2 _ _ fun z hz => by
      obtain ⟨Z, z1Impl, z2Impl⟩ := F.split
      rw [← subIdentity_12 _ _ Z Z]
      refine add_mem (z2Impl _ st s hs _ (spanInsertMemSubmodule hz)) ?_
      obtain ⟨γ, -, rfl⟩ := hz
      have := arithmeticActionEqSpanInsert lv (ρ false (γ * T * γ⁻¹)) Z
      rw [z1Impl] at this
      simp only [cjImpl]
      rw [mulIdentity_55, congrArg (· * spanInsert _) this, mul_assoc, integrableGtNorm, mul_one, sub_self]
      exact zero_mem _
    refine (rr G _ _ A _ B U _ N v hB hT sh sh hn hp hN ssImpl).imp (fun h => ⟨s false - arithmeticAction (ρ false T).1 (s false),
      fun γ => sub_eq_zero.2 ?_, fun k => h1 ?_⟩) fun ⟨m, m1, prodEqMul, maxLeMaxRightMap⟩ => ⟨m, m1, prodEqMul, fun l hl => maxLeMaxRightMap l ?_⟩
    · have m : ρ false γ * ρ false T * (ρ false γ)⁻¹ ∈ subgroupInProof_35 (spanInsert v) := h _ (spanInsertMemSubmodule ⟨γ, top γ, rfl⟩)
      have m' : Commute (spanInsert ((ρ false γ).1.1 * (ρ false T)⁻¹.1.1 * (ρ false γ)⁻¹.1.1)) (spanInsert v) := by
        have := inv_mem m
        rw [conj_inv] at this
        exact this
      have := (h _ (spanInsertMemSubmodule_2 (st γ) _ (ssImpl _ (spanInsertMemSubmodule yMemSubmonoidClosure)))).mul_left m'
      rw [spanInsertIdentity, spanInsertIdentity, mulIdentity_55, ← mul_assoc, ← mul_assoc, mul_assoc _ _ (spanInsert (ρ false γ).1.1), integrableGtNorm, mul_one,
        mul_assoc (spanInsert (ρ false γ).1.1), sub_mul, mul_assoc (ad D.L ℝ _), auxTerm, mul_one, ← arithmeticActionEqSpanInsert lv, ← subIdentity, ← arithmeticActionEqSpanInsert lv] at this
      exact this
    · rw [mulVec_sub, valueEqZero_5, zero_sub, neg_eq_zero] at k
      have e1 := ((eq _ hn.1).2 _ (TorCondition.aevalMemO (subgroupEquiv_2 lv _) hn.1)).1 k
      have finrankEqSubmodule : ∀ k : ℕ, s false = arithmeticAction ((ρ false T).1 ^ k) (s false) := fun k => by
        induction k with
        | zero => exact (arithmeticActionEqEval _).symm
        | succ k ih => rw [pow_succ, arithmeticActionIdentity, ← e1, ← ih]
      refine Subtype.ext (Units.ext ((un _ _ (max 2 ‖s false‖ ^ e) 0 (F.four false T) fun k => ?_).2 rfl))
      rw [pow_zero, mul_one, ← Units.val_pow_eq_pow_val]
      exact (((((eq _ hn.1).2 _ hn.1).2 1 fun _ => ⟨(one_mul _).ge, (one_mul _).ge⟩).2 _ (le_max_left _ _)
        (one_le_two.trans (le_max_left _ _)) (le_max_right _ _)).2 _ (pow_mem (ρ false T).2 k) (finrankEqSubmodule k)).1
    · rintro _ ⟨γ, -, rfl⟩
      simpa only [cjImpl] using hl γ

variable {U V W : CoeffConstantZeroCondition D.n} {x y : MatrixMvPolynomialCondition D.n ℝ}
theorem submoduleIff_32 : x ∈ submoduleInProof_2 (matrixInProof_96 D U U) ↔ ∀ a ∈ U, ad D.L ℝ x *ᵥ isAdicCompleteIdeal a ∈ submoduleInProof_2 U :=
  ⟨fun h a m => toRMemSubmodule.2 fun φ => by rw [matrixIdentityMapNegEq, mulVecDotProductEq]; exact neg_mem (submoduleIffMul.1 (toRMemSubmodule.1 h φ) a m),
    fun h => toRMemSubmodule.2 fun φ => submoduleIffMul.2 fun a m => by rw [mulVecDotProductEq, ← matrixIdentityMapNegEq]; exact neg_mem (toRMemSubmodule.1 (h a m) φ)⟩
theorem subMatrix_2 : D.Sub (matrixInProof_96 D U U) := fun u p u' p' => submoduleIffMul.2 fun c k => by
  rw [arithmeticEqMvPolynomial, mulVecDotProductEq u]
  exact add_mem (submoduleIffMul.1 p' _ (submoduleIffMul.1 p c k)) (neg_mem (submoduleIffMul.1 p _ (submoduleIffMul.1 p' c k)))
theorem wMembership_9 (pf : D.aevalEqPolynomial V = V) (le : V ≤ W) {z} (h : ∀ a ∈ V, ad D.L ℚ z *ᵥ a ∈ matrixInProof_96 D W W) : ∀ a ∈ V, ad D.L ℚ z *ᵥ a ∈ W :=
  fun _ m => (Submodule.span_le (p := W.comap (ad D.L ℚ z).mulVecLin)).2 (by
    rintro _ ⟨b, p, c, q, rfl⟩
    change ad D.L ℚ z *ᵥ ad D.L ℚ b *ᵥ c ∈ W
    rw [arithmeticEqMvPolynomial, mulVecDotProductEq (ad D.L ℚ z *ᵥ b)]
    exact add_mem (neg_mem (submoduleIffMul.1 (h b p) c (le q))) (submoduleIffMul.1 (h c q) b (le p))) (pf.ge m)
theorem valuationBound_6 (a : D.IntegralIdentityLogCondition U y) (b : ∀ u ∈ U, ∀ u' ∈ U, ad D.L ℚ u *ᵥ u' ∈ W) : submoduleInProof_2 (matrixInProof_96 D U U) ⊓ D.pp y ≤ submoduleInProof_2 W := fun x m => by
  rw [← neg_mem_iff, ← mulVecLinApplyMulVecMulVecEq a.1 m.2, mulVecDotProductEq y x]
  exact submoduleMembership_3 (fun u p u' q => submoduleMembership (b u p u' q)) y a.2.2 _ (neg_mem (wMembership (submoduleIff_32.1 m.1) y a.2.2))
theorem wLeMatrix (t : D.valuationPrimes V y) (o : D.SubSubmoduleCondition W y) (le : V ≤ W) (h : submoduleInProof_2 W ⊓ D.pp y ≤ submoduleInProof_2 V) : W ≤ matrixInProof_96 D V V :=
  fun a m => submoduleIffMul.2 fun b q => by
  have s := t.1.2.1
  rw [mulVecDotProductEq]
  refine neg_mem (t.2 (V ⊓ V.comap (ad D.L ℚ a).mulVecLin) (fun u p u' p' => ⟨s u p.1 u' p'.1, ?_⟩) ?_ q).2
  · change ad D.L ℚ a *ᵥ ad D.L ℚ u *ᵥ u' ∈ V
    rw [arithmeticEqMvPolynomial]
    exact add_mem (s _ p.2 _ p'.1) (s _ p.1 _ p'.2)
  · rintro _ ⟨x1, z, rfl⟩
    have c := TorCondition.submoduleMembership_21 o (o.2.2 a m)
    refine submoduleIdentity_4.ge ⟨x1, submoduleIffMatrix.2 ?_⟩
    rw [← matrixIdentity_12, ← add_sub_cancel_right (ad D.L ℝ (isAdicCompleteIdeal a)) (ad D.L ℝ (ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ isAdicCompleteIdeal a)), ← addIdentity_2, sub_mulVec]
    refine sub_mem (h ⟨lieSub_2 o.2.1 _ (add_mem (submoduleMembership m) c) _ (submoduleBound le x1), ?_⟩) (lieSub_2 s _ (h ⟨c, _, rfl⟩) _ x1)
    rw [mulVecLin_apply, arithmeticEqMvPolynomial, mulVecDotProductEq _ y, mulVec_add, mulVecLinApplyMulVecMulVecEq (x := ad D.L ℝ y *ᵥ isAdicCompleteIdeal a) o.1 ⟨_, rfl⟩, add_neg_cancel, neg_zero, valueEqZero,
      zero_mulVec, zero_add]
    exact ⟨_, rfl⟩
theorem sMemEval (lv : F.CanonicalHeightsImpl) (F : FamImpl ρ 𝒯) {s} (hs : s ∈ 𝒯) (a : D.IntegralIdentityLogCondition U (s false)) : ∃ W ≤ U,
    (∀ x, (∀ γ, arithmeticAction (ρ false γ).1 x ∈ submoduleInProof_2 U) → x ∈ submoduleInProof_2 W) ∧ ∀ t ∈ 𝒯, D.SubSubmoduleCondition W (t false) := by
  obtain ⟨W, mem⟩ : ∃ W, ∀ x, x ∈ submoduleInProof_2 W ↔ ∀ γ, arithmeticAction (ρ false γ).1 x ∈ submoduleInProof_2 U := ⟨⨅ γ, U.comap (algebraMapIffMul (ρ false γ).1).mulVecLin, fun x => by
    rw [iInf, submoduleIff_9, Set.forall_mem_range]
    exact forall_congr' fun γ => by rw [submoduleIffMatrix, TorCondition.matrixEqArithmeticAction]⟩
  have st : ∀ γ, ∀ x ∈ submoduleInProof_2 W, arithmeticAction (ρ false γ).1 x ∈ submoduleInProof_2 W := fun γ x m => (mem _).2 fun δ => by
    have := (mem x).1 m (δ * γ)
    rwa [map_mul, Subgroup.coe_mul, arithmeticActionIdentity] at this
  have k := @subMemSubmodule_11 _ _ _ _ _ lv F W fun γ b m => submoduleIff_8.1 (by rw [TorCondition.matrixIdentity_113, TorCondition.matrixEqArithmeticAction]; exact st γ _ (submoduleMembership m))
  have colIdentity : ∀ (γ : D.subMembership 3) b c, arithmeticAction γ.1 (ad D.L ℝ b *ᵥ c) = ad D.L ℝ (arithmeticAction γ.1 b) *ᵥ arithmeticAction γ.1 c := fun γ => MvPolynomialIsHomogeneousCondition.colIdentity (idealIdentityIdentity_3 (subgroupEquiv_2 lv γ))
  have le : submoduleInProof_2 W ≤ submoduleInProof_2 U := fun x m => by
    have := (mem x).1 m 1
    rwa [map_one, Subgroup.coe_one, arithmeticActionEqEval] at this
  refine ⟨W, submoduleIff_2.1 le, fun x => (mem x).2, fun t ht => ⟨(F.mem t ht).1 _, fun b p c q => submoduleIff_8.1 ((mem _).2 fun γ => ?_),
    fun b p => ?_⟩⟩
  · rw [← matrixIdentityMapNegEq_2, colIdentity]
    exact lieSub_2 a.2.1 _ ((mem _).1 (submoduleMembership p) γ) _ ((mem _).1 (submoduleMembership q) γ)
  · rw [← sub_add_cancel (t false) (s false), addIdentity_2, add_mulVec]
    refine add_mem (k ht hs (submoduleMembership p)) ((mem _).2 fun γ => ?_)
    rw [colIdentity, ← sub_add_cancel (arithmeticAction (ρ false γ).1 (s false)) (s false), addIdentity_2, add_mulVec]
    exact add_mem (le (k ((F.mem s hs).2 γ) hs (st γ _ (submoduleMembership p)))) (lieSub_2 a.2.1 _ a.2.2 _ ((mem _).1 (submoduleMembership p) γ))

theorem haveIAlgebraMap : CoefficientNormCondition := fun lv _ dimInProof_3 dimInProof_2 _ _ colLeSpan D => by
  obtain ⟨c, colLeSpan⟩ := colLeSpan D
  refine ⟨2 * c, fun G _ ρ 𝒯 _ B F _ hB s hs τ hτ U N v U' N' ha p ⟨x, x2Impl, powBoundInProof_2⟩ ha' hd hN hn => ?_⟩
  have analyticAtGtPolynomial : ∀ {U y}, D.SubSubmoduleCondition U y → D.IntegralIdentityLogCondition (matrixInProof_96 D U U) y := fun o => ⟨o.1, subMatrix_2, submoduleIff_32.2 o.2.2⟩
  obtain ⟨W, le, mem, inlEqMvPolynomial⟩ := sMemEval lv F hs (analyticAtGtPolynomial (submoduleSpanInduction ha.1))
  obtain ⟨V, k1Impl, k2Impl, k3⟩ := (dimInProof_2 D W _).1 (inlEqMvPolynomial s hs)
  have pf := ((dimInProof_2 D V _).2 k2Impl).2.1
  have k4 : submoduleInProof_2 W ⊓ D.pp (s false) ≤ submoduleInProof_2 V := (Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (submoduleBound k1Impl)) (by
    rw [finrankEqMinpolyIdentity (inlEqMvPolynomial s hs), finrankEqMinpolyIdentity k2Impl.1]
    exact Nat.mul_le_mul_left 2 ((dimInProof_3 D W _ (inlEqMvPolynomial s hs)).2.1 V k2Impl.1 k3.ge).1)).ge.trans inf_le_left
  have m1 : V ≤ D.subDep (s false) := k2Impl.2 _ (subDep_2 hn.1).2.1 ((inf_le_inf_right _ (submoduleBound (k1Impl.trans le))).trans (valuationBound_6 ha.1 ha.2))
  have o' := submoduleSpanInduction ha'.1
  have m0 := (((dimInProof_3 D U' _ o').2.1 _ (submoduleSpanInduction (analyticAtGtPolynomial o')) fun _ m => ⟨m.1, submoduleBound (fun a q => submoduleIffMul.2 fun b r => o'.2.1 b r a q) m.2⟩).2
    (Nat.div_le_div_right (Submodule.finrank_mono (le_inf (valuationBound_6 ha'.1 o'.2.1) inf_le_right)))).ge
      ⟨hn.1, sub_mem (analyticAtGtPolynomial hn).2.2 (analyticAtGtPolynomial o').2.2⟩
  have prodEqMul : V ≤ U' := m1.trans (sInf_le ⟨o'.2.1, sub_add_cancel (s false) (τ false) ▸ add_mem m0.2 ha'.1.2.2⟩)
  have maxLeMaxRightMap : D.subDep (τ false) ≤ matrixInProof_96 D W W := sInf_le (analyticAtGtPolynomial (inlEqMvPolynomial τ hτ)).2
  obtain ⟨M, n1, n2Impl⟩ := colLeSpan U' V _ N' hn k2Impl.1 prodEqMul (fun z q => wMembership_9 pf le_rfl fun a h => wLeMatrix k2Impl (inlEqMvPolynomial s hs) k1Impl k4
    (wMembership_9 pf k1Impl (fun a h => maxLeMaxRightMap (ha'.2 z q a (prodEqMul h))) a h)) pf hd
  refine ⟨V, M, fun h0 => powBoundInProof_2 ?_, k2Impl, m1, n2Impl, (Nat.cast_le.2 n1).trans ?_⟩
  · refine (submoduleIff (U := V) (W := ⊥)).2 (fun w k => ?_) (k4 ⟨TorCondition.submoduleMembership_21 (inlEqMvPolynomial s hs) (mem x fun γ =>
      submoduleIff_32.2 ((spanInsertIffSubmodule p (submoduleSpanInduction ha.1) _).1 (x2Impl γ))), _, rfl⟩)
    rw [h0, Submodule.mem_bot] at k
    exact k ▸ funext fun _ => Rat.cast_zero
  · push_cast
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) c

end PureShimura.MonodromyBounds.Ab
