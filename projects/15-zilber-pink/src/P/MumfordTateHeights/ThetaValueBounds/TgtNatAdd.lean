import P.MumfordTateHeights.ThetaValueBounds.Approx
import P.MumfordTateHeights.ThetaValueBounds.SubalgebraCoreCondition

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaValueBounds
open Matrix Complex NumberField SiegelModularVarieties SiegelModularVarieties.MumfordTateBounds
open OptimalSubvarieties.ThetaGaloisOrbits (closedBallMembership IsSymmSubCondition)
open ThetaFunctions (subalgebraEnd_2 isAlgebraicIff)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def SubmoduleSpanCondition_3 {R : Type} [CommRing R] (c : R) (A : matrixSymplecticGroup (g + r) R) : Prop :=
  ∀ j i, A (.inr (Fin.natAdd g j)) i = if .inr (Fin.natAdd g j) = i then c else 0
theorem SubmoduleSpanCondition_3.mul {R : Type} [CommRing R] {c d : R} {A B : matrixSymplecticGroup (g + r) R} (a : SubmoduleSpanCondition_3 c A) (b : SubmoduleSpanCondition_3 d B) : SubmoduleSpanCondition_3 (c * d) (A * B) :=
  fun j i => by simp only [mul_apply, a j, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, b j, mul_ite,
    mul_zero]
theorem SubmoduleSpanCondition_3.map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {c : R} {A : matrixSymplecticGroup (g + r) R} (a : SubmoduleSpanCondition_3 c A) :
    SubmoduleSpanCondition_3 (f c) (f.mapMatrix A) := fun j i => (congrArg f (a j i)).trans (by rw [apply_ite f, map_zero])
theorem numInProof_4 {c : ℚ} {A : matrixSymplecticGroup (g + r) ℤ} (a : SubmoduleSpanCondition_3 c (isAlgebraicIff A)) : SubmoduleSpanCondition_3 c.num A := fun j i =>
  (congrArg Rat.num (a j i)).trans (apply_ite Rat.num _ _ _)
theorem rowSingleApply {σ} {T T' : Pt (g + r)} {u} (mk : SrcTgtPureClsData σ T T' u) (N : ℕ) : SubmoduleSpanCondition_3 1 (u N) := fun j i => by
  rw [mk.row, Pi.single_apply]
  exact if_congr eq_comm rfl rfl
def submoduleInProof_525 (g r : ℕ) : Submodule ℚ (matrixSymplecticGroup (g + r) ℚ) where
  carrier := {A | ∃ c, SubmoduleSpanCondition_3 c A}
  zero_mem' := ⟨0, fun _ _ => (ite_self _).symm⟩
  add_mem' := fun ⟨c, a⟩ ⟨d, b⟩ => ⟨c + d, fun j i => by rw [Matrix.add_apply, a, b, ite_add_ite, add_zero]⟩
  smul_mem' := fun t _ ⟨c, a⟩ => ⟨t * c, fun j i => by rw [Matrix.smul_apply, a, smul_eq_mul, mul_ite, mul_zero]⟩

theorem lowEqInr {R : Type} [CommRing R] (A : matrixSymplecticGroup (g + r) R) (j : Fin r) :
    (Aᵀ * J _ R) *ᵥ low R g j = A (.inr (Fin.natAdd g j)) := by
  ext i
  simp [low, J, mul_apply, one_apply]

theorem lowIff_4 {R : Type} [CommRing R] {A B : matrixSymplecticGroup (g + r) R} (h : Bᵀ * J _ R = J _ R * A) (c : R) :
    (∀ j, A *ᵥ low R g j = c • low R g j) ↔ SubmoduleSpanCondition_3 c B := forall_congr' fun j => by
  rw [← funext_iff, show (fun i => if .inr (Fin.natAdd g j) = i then c else 0) = (c • 1 : matrixSymplecticGroup (g + r) R) (.inr (Fin.natAdd g j)) from
    funext fun i => by simp [one_apply], ← lowEqInr B, ← lowEqInr (c • 1), h, transpose_smul, transpose_one, smul_one_mul,
    smul_mulVec, ← mulVec_mulVec, ← mulVec_smul]
  refine ⟨congrArg _, fun h => ?_⟩
  simpa [← mul_assoc, J_squared, neg_mulVec, mulVec_smul] using congrArg (J _ R *ᵥ ·) h

theorem coeffMembershipIdentity_7 {R : Type} [CommRing R] {A B : matrixSymplecticGroup (g + r) R} {c d : R} (hA : ∀ j, A *ᵥ low R g j = c • low R g j)
    (hB : SubmoduleSpanCondition_3 d B) : coeffMembership (A * B) = coeffMembership A * coeffMembership B := by
  have ne : ∀ (i : Fin g) (j : Fin r), Fin.castAdd r i ≠ Fin.natAdd g j := fun i j h => by
    have := congrArg Fin.val h
    simp at this
    omega
  ext a b
  have : ∀ j, A (Sum.map (Fin.castAdd r) (Fin.castAdd r) a) (.inl (Fin.natAdd g j)) = 0 := fun j => by
    have := congrFun (hA j) (Sum.map (Fin.castAdd r) (Fin.castAdd r) a)
    rcases a with a | a <;> simpa [low, ne] using this
  rcases b with b | b <;> simp [coeffMembership, mul_apply, Fin.sum_univ_add, this, hB _, (ne _ _).symm]

theorem mulEqAdd_137 {R n : Type} [CommRing R] [Fintype n] [DecidableEq n] {U V a ω : Matrix n n R} {k : ℤ}
    (hω : ω * ω = -1) (hk : Uᵀ * ω * U = k • ω) (hV : V * U = 1) (ha : aᵀ * ω + ω * a = 0) :
    (k • V)ᵀ * ω = ω * U ∧ (U * a * V)ᵀ * ω + ω * (U * a * V) = 0 := by
  have hU := mul_eq_one_comm.1 hV
  have e1 : (k • V)ᵀ * ω = ω * U := by
    rw [transpose_smul, smul_mul_assoc, ← mul_smul_comm, ← hk, mul_assoc, ← mul_assoc, ← transpose_mul, hU, transpose_one, one_mul]
  have e2 : Uᵀ * ω = k • ω * V := by rw [← hk, mul_assoc, hU, mul_one]
  refine ⟨e1, ?_⟩
  rw [transpose_mul, transpose_mul, mul_assoc, mul_assoc, e2, ← mul_assoc ω, ← mul_assoc ω, ← e1, transpose_smul]
  simp only [smul_mul_assoc, mul_smul_comm, mul_assoc, ← smul_add, ← mul_add]
  rw [← mul_assoc, ← mul_assoc, ← add_mul, ha, zero_mul, mul_zero, smul_zero]

theorem finrankBound_75 {G : ℕ} {u u' : ℕ → matrixSymplecticGroup G ℤ} {𝔩 lieInProof_138 : Lie G} (h : ∀ N, 0 < N → CoreCondition N (u' N * u N) 1)
    (hc : SupportMonomialCondition u (mulEqDiagonal 𝔩) (mulEqDiagonal lieInProof_138)) : Module.finrank ℚ 𝔩 ≤ Module.finrank ℚ lieInProof_138 := by
  have h1 := coreConditionIff.1 (h 2 two_pos)
  rw [map_mul, map_one] at h1
  have h2 := mul_eq_one_comm.1 h1
  rw [← Nat.pow_le_pow_iff_right one_lt_two, ← MumfordTateBounds.T.cardEqFinrank_13 two_pos, ← MumfordTateBounds.T.cardEqFinrank_13 two_pos]
  exact Nat.card_le_card_of_injective (fun x => ⟨fractionRingAlgebraMap 2 (u 2) * x * fractionRingAlgebraMap 2 (u' 2), by
      obtain ⟨_, ⟨A, hA⟩, rfl⟩ := x
      obtain ⟨B, hB, e⟩ := hc 2 two_pos A hA
      refine ⟨⟨B, hB⟩, show fractionRingAlgebraMap 2 B = fractionRingAlgebraMap 2 (u 2) * fractionRingAlgebraMap 2 A * fractionRingAlgebraMap 2 (u' 2) from ?_⟩
      rw [← map_mul, coreConditionIff.1 e, map_mul, mul_assoc, h2, mul_one]⟩) fun x y e => Subtype.ext (by
    have := congrArg (fun z => fractionRingAlgebraMap 2 (u' 2) * z.1 * fractionRingAlgebraMap 2 (u 2)) e
    simpa only [← mul_assoc, h1, one_mul, mul_assoc _ (fractionRingAlgebraMap 2 (u' 2)) (fractionRingAlgebraMap 2 (u 2)), mul_one] using this)

def submoduleInProof_529 (τ : Pt g) : Submodule ℚ (matrixSymplecticGroup g ℚ) := Subalgebra.toSubmodule (Subalgebra.centralizer ℚ (mulEqDiagonal (SiegelModularVarieties.subDep τ)))

theorem addIdentity_695 {G L : ℕ} {W : Submodule ℚ (matrixSymplecticGroup G ℚ)} {x y : matrixSymplecticGroup G ℤ} (h : isAlgebraicIff y ∈ W) (e : fractionRingAlgebraMap L x = fractionRingAlgebraMap L y) {t : matrixSymplecticGroup G ℚ}
    (ht : t = isAlgebraicIff x) : ∃ w ∈ W, ∃ z, t = w + isAlgebraicIff ((L : ℤ) • z) := by
  obtain ⟨z, rfl⟩ := ThetaFunctions.matrixIff.1 (coreConditionIff.2 e)
  exact ⟨_, h, z, ht.trans (ThetaFunctions.addIdentity_75 _ _)⟩

theorem mulEqW_5 {R : Type} [Ring R] {U V A Y Z W : R} (i1Impl : V * U = 1) (i2Impl : U * V = 1) (c0 : V * Z = Y * V)
    (c1 : U * (A * Y - Y * A) = W * U) : U * A * V * Z - Z * (U * A * V) = W := by
  linear_combination (norm := noncomm_ring) U * A * c0 + i2Impl * (Z * U * A * V) - U * c0 * (U * A * V) -
    U * Y * i1Impl * (A * V) + c1 * V + W * i2Impl

theorem mulEqAdd_182 {R : Type} [Ring R] {U V A B B' ψ : R} {m : ℤ} (i2Impl : U * V = 1) (c1 : U * B = B' * U)
    (c2 : U * (m • A - B) = ψ * U) : m • (U * (A * V)) = B' + ψ := by
  rw [← mul_one (B' + ψ), ← i2Impl, ← mul_assoc (B' + ψ), add_mul, ← c1, ← c2, ← mul_add, add_sub_cancel, mul_smul_comm,
    smul_mul_assoc, mul_assoc]

theorem mulEqAdd_148 {σ} {T T' : Pt (g + r)} {u} (mk : SrcTgtPureClsData σ T T' u) {L : ℕ} (h : 0 < L) {V A : matrixSymplecticGroup (g + r) ℤ}
    (i1Impl : fractionRingAlgebraMap L V * fractionRingAlgebraMap L (u L) = 1) (sp : SubringIsHomogeneousOneData (derivationInProof A)) : ∃ k : ℤ, (k • fractionRingAlgebraMap L V)ᵀ * J _ _ = J _ _ * fractionRingAlgebraMap L (u L) ∧
      fractionRingAlgebraMap L ((u L * A * V)ᵀ * J _ ℤ + J _ ℤ * (u L * A * V)) = fractionRingAlgebraMap L 0 := by
  have evalEqZero_14 : Aᵀ * J _ ℤ + J _ ℤ * A = 0 := MumfordTateBounds.T.injectiveInProof_6 (by
    rw [MumfordTateBounds.T.derivationIdentity_9, MumfordTateBounds.T.mulIdentity_12, MumfordTateBounds.T.mulIdentity_12, MumfordTateBounds.T.oneApplyCastInjectiveEq]
    exact sp.trans (map_zero ThetaFunctions.matrixInProof_222).symm)
  obtain ⟨k, -, hk⟩ := mk.mul L h
  have j : fractionRingAlgebraMap L (J (Fin (g + r)) ℤ) = J _ _ := Matrix.map_J _ _
  have t : ∀ y : matrixSymplecticGroup (g + r) ℤ, fractionRingAlgebraMap L yᵀ = (fractionRingAlgebraMap L y)ᵀ := fun _ => rfl
  have := congrArg (fractionRingAlgebraMap L) evalEqZero_14
  simp only [coreConditionIff, map_mul, map_zsmul, map_add, map_zero, j, t] at hk this ⊢
  exact ⟨k, mulEqAdd_137 (J_squared _ _) hk i1Impl this⟩

theorem coeffMembershipIdentity_18 {σ} {T T' : Pt (g + r)} {u} (mk : SrcTgtPureClsData σ T T' u) {L : ℕ} (h : 0 < L) {V A : matrixSymplecticGroup (g + r) ℤ}
    (i1Impl : fractionRingAlgebraMap L V * fractionRingAlgebraMap L (u L) = 1) (hV : SubmoduleSpanCondition_3 1 V) (p : LowLieCondition (derivationInProof A)) {d : ℤ} (hA : SubmoduleSpanCondition_3 d A) :
    fractionRingAlgebraMap L (coeffMembership (u L)) * fractionRingAlgebraMap L (coeffMembership V) = 1 ∧ fractionRingAlgebraMap L (coeffMembership (u L * A * V)) = fractionRingAlgebraMap L (coeffMembership (u L)) * (fractionRingAlgebraMap L (coeffMembership A) * fractionRingAlgebraMap L (coeffMembership V)) := by
  obtain ⟨k, s1, -⟩ := mulEqAdd_148 mk h i1Impl p.1
  obtain ⟨-, c, hc⟩ := p
  have r' := hV.map (Int.castRingHom (ZMod L))
  have lo := (lowIff_4 s1 k).2 fun j i => (congrArg (k • ·) (r' j i)).trans (by split_ifs <;> simp)
  refine ⟨(coeffMembershipIdentity_7 lo r').symm.trans ((congrArg coeffMembership (mul_eq_one_comm.1 i1Impl)).trans
    (submatrix_one _ ((Fin.castAdd_injective _ _).sumMap (Fin.castAdd_injective _ _)))), ?_⟩
  rw [← map_mul, mul_assoc, show coeffMembership A * coeffMembership V = coeffMembership (A * V) from MumfordTateBounds.T.injectiveInProof_6 ((MumfordTateBounds.T.mulIdentity_12 _ _).trans
    ((congrArg coeffMembership (MumfordTateBounds.T.mulIdentity_12 _ _)).trans (coeffMembershipIdentity_7 hc (hV.map (Int.castRingHom ℚ)))).symm)]
  exact (congrArg coeffMembership (map_mul (fractionRingAlgebraMap L) _ _)).trans (coeffMembershipIdentity_7 lo ((hA.mul hV).map (Int.castRingHom (ZMod L))))

theorem mulIdentity_1060 (f : Frame) {σ} {τ τ' : Pt g} {u} (mk : SrcTgtCoreConditionToRData σ τ τ' u) {𝔩 lieInProof_138} (hl : PlaceSubmoduleCondition 𝔩 τ) (hl' : PlaceSubmoduleCondition lieInProof_138 τ')
    {a : matrixSymplecticGroup g ℤ} (h : ∃ b ∈ 𝔩, derivationInProof a - b ∈ subalgebraEnd_2 (-ofRealIdentity τ)) : ∃ m : ℕ, 0 < m ∧ ∀ L, 0 < L → ∃ y, isAlgebraicIff y ∈ lieInProof_138.toSubmodule ⊔ submoduleInProof_529 τ' ∧
      ∀ V, fractionRingAlgebraMap L (u L) * V = 1 → (m : ℤ) • (fractionRingAlgebraMap L (u L) * (fractionRingAlgebraMap L a * V)) = fractionRingAlgebraMap L y := by
  obtain ⟨b, hb, en⟩ := h
  obtain ⟨m, B, m0, hB⟩ := ThetaFunctions.aevalIdentity_34 b
  obtain ⟨𝔨, t, caImpl, -, -, le, -⟩ := (f.frameInProof_35 g σ _ _ _ mk).2 𝔩 hl.1
  have kl := ((f.frameInProof_19 g 𝔨 _).2 t).2.2 lieInProof_138 _ hl'.1.1 (hl'.2.2 ▸ fun x hx => ⟨hx.1, MumfordTateBounds.T.submoduleBound (le hl.2.1) hx.2⟩)
  obtain ⟨⟨w, -, submoduleInProof_59⟩, a3⟩ := f.frameInProof_31 g σ _ _ _ mk
  obtain ⟨φ, prodEqZero, twoInProof_2⟩ := a3 (derivationInProof ((m : ℤ) • a - B)) (by
    rw [MumfordTateBounds.T.derivationIdentity_5, MumfordTateBounds.T.mapApplyMatrixEq, show derivationInProof B = _ from hB.symm, Int.cast_natCast, ← smul_sub, MumfordTateBounds.T.toRIdentity_3,
      mul_smul_comm, smul_mul_assoc]
    exact congrArg _ (neg_injective ((neg_mul _ _).symm.trans (en.trans (mul_neg _ _)))))
  obtain ⟨ψ, rfl, hψ⟩ := denEqOne mk.zModIdentity submoduleInProof_59 prodEqZero
  refine ⟨m, m0, fun L hLNonneg => ?_⟩
  obtain ⟨B', h1, c1⟩ := caImpl L hLNonneg B (show isAlgebraicIff B ∈ 𝔩 from hB ▸ 𝔩.smul_mem _ hb)
  have c2 := hψ L hLNonneg
  simp only [coreConditionIff, map_mul, map_sub, map_zsmul] at c1 c2
  refine ⟨B' + ψ, ?_, fun V hV => (mulEqAdd_182 hV c1 c2).trans (map_add _ _ _).symm⟩
  rw [ThetaFunctions.addIdentity_75]
  exact Submodule.add_mem_sup (kl h1) ((subalgebraEndIffSubDep f mk.tgt _).1 ((neg_mul _ _).trans ((congrArg _ twoInProof_2).trans (mul_neg _ _).symm)))

theorem mkOverSpec (x : Ext) {σ} {T T' : Pt (g + r)} {u} (mk : SrcTgtPureClsData σ T T' u) {𝔲 : Sub r} (subIsSymm : IsSymmSubCondition 𝔲) :
    SupportMonomialCondition u (mulEqDiagonal (closedBallMembership 𝔲 T)) (mulEqDiagonal (closedBallMembership 𝔲 T')) := by
  obtain ⟨u', mk', lieLeNorm⟩ := ((x.overSpec.2.1 g r).1 σ T T' u mk).1
  obtain ⟨𝔩, hl⟩ := (fullCondition_7 x.fr g _ mk.pure.src).2.2.1
  obtain ⟨lieInProof_138, hl'⟩ := (fullCondition_7 x.fr g _ mk.pure.tgt).2.2.1
  replace lieLeNorm : ∀ L, 0 < L → fractionRingAlgebraMap L (u' L) * fractionRingAlgebraMap L (u L) = 1 := fun L h => by
    simpa only [map_mul, map_one] using coreConditionIff.1 (lieLeNorm L h)
  intro N inlInr_2 A hA
  obtain ⟨p, co, en⟩ := (lieIff x mk.src subIsSymm hl _).1 hA
  obtain ⟨d, row⟩ : ∃ d, SubmoduleSpanCondition_3 d A := p.2.elim fun c hc => ⟨_, numInProof_4 ((lowIff_4 (A := -isAlgebraicIff A)
    ((eq_neg_of_add_eq_zero_left p.1).trans (mul_neg _ _).symm) (-c)).1 fun j => by
      rw [neg_mulVec, neg_smul]; exact congrArg _ (hc j))⟩
  obtain ⟨e, e0, H⟩ := approx (fun L => u L * A * u' L) (mulEqDiagonal (closedBallMembership 𝔲 T')) fun y H => by
    have hEqInProof_40 : SubringIsHomogeneousOneData y := H _ (LinearMap.mulRight ℚ (J _ ℚ) ∘ₗ (transposeLinearEquiv _ _ ℚ ℚ).toLinearMap +
      LinearMap.mulLeft ℚ (J _ ℚ)) ⊥ 1 one_pos fun L hLNonneg => addIdentity_695 (map_zero ThetaFunctions.matrixInProof_222)
        (mulEqAdd_148 mk hLNonneg (lieLeNorm L hLNonneg) p.1).choose_spec.2 (by
          clear * -
          rw [ThetaFunctions.addIdentity_75, ThetaFunctions.mulIdentity_7 _ (J _ ℤ), ThetaFunctions.mulIdentity_7 (J _ ℤ), show isAlgebraicIff (J _ ℤ) = _ from MumfordTateBounds.T.oneApplyCastInjectiveEq, Nat.cast_one, one_smul]
          rfl)
    refine (lieIff x mk.tgt subIsSymm hl' y).2 ⟨hEqInProof_40, ?_⟩ (fun Y hY => ?_) ?_
    · obtain ⟨c, hc⟩ := H _ LinearMap.id (submoduleInProof_525 g r) 1 one_pos fun L hLNonneg => addIdentity_695 (L := L) (W := submoduleInProof_525 g r)
        ⟨_, (((rowSingleApply mk L).mul row).mul (rowSingleApply mk' L)).map (Int.castRingHom ℚ)⟩ rfl (one_smul ℚ _)
      exact ⟨-c, fun j => neg_injective (by
        rw [← neg_mulVec, neg_smul, neg_neg]
        exact (lowIff_4 ((eq_neg_of_add_eq_zero_left hEqInProof_40).trans (mul_neg _ _).symm) c).2 hc j)⟩
    · obtain ⟨m, Z, m0, hZImpl⟩ := ThetaFunctions.aevalIdentity_34 Y
      refine H _ (LinearMap.mulRight ℚ Y - LinearMap.mulLeft ℚ Y) (lieInProof_2 𝔲 T').toSubmodule m m0 fun L hLNonneg => ?_
      clear H
      obtain ⟨Y₀, h0, c0⟩ := (x.overSpec.2.2 g r _ _ _ _ 𝔲 mk' subIsSymm).2 L hLNonneg Z (Set.mem_of_eq_of_mem hZImpl.symm
        ⟨(lieInProof_2 𝔲 T').smul_mem _ hY.1, Submodule.smul_mem _ (m : ℚ) hY.2⟩)
      obtain ⟨W, h1, c1⟩ := (x.overSpec.2.2 g r _ _ _ _ 𝔲 mk subIsSymm).2 L hLNonneg (A * Y₀ - Y₀ * A) (by
        rw [MumfordTateBounds.T.derivationIdentity_5, MumfordTateBounds.T.mulIdentity_12, MumfordTateBounds.T.mulIdentity_12]; exact co _ h0)
      refine addIdentity_695 (x := u L * A * u' L * Z - Z * (u L * A * u' L)) h1.1 ?_ ?_
      · simp only [coreConditionIff, map_mul, map_sub] at c0 c1 ⊢
        exact mulEqW_5 (lieLeNorm L hLNonneg) (mul_eq_one_comm.1 (lieLeNorm L hLNonneg)) c0 c1
      · clear * - hZImpl
        change _ = derivationInProof _
        rw [MumfordTateBounds.T.derivationIdentity_5, MumfordTateBounds.T.mulIdentity_12 _ Z, MumfordTateBounds.T.mulIdentity_12 Z, show derivationInProof Z = _ from hZImpl.symm, mul_smul_comm, smul_mul_assoc,
          ← smul_sub]
        rfl
    · obtain ⟨m, m0, h⟩ := mulIdentity_1060 x.fr mk.pure hl hl' (a := coeffMembership A) en
      obtain ⟨b', hb', a, ha, e⟩ := Submodule.mem_sup.1 (H _ ⟨⟨coeffMembership, fun _ _ => rfl⟩, fun _ _ => rfl⟩
        (lieInProof_138.toSubmodule ⊔ submoduleInProof_529 (rankLeMinpoly T')) m m0 fun L hLNonneg => (h L hLNonneg).elim fun y h =>
          have q := coeffMembershipIdentity_18 mk hLNonneg (lieLeNorm L hLNonneg) (rowSingleApply mk' L) p row
          addIdentity_695 (x := (m : ℤ) • coeffMembership (u L * A * u' L)) h.1 ((map_zsmul _ _ _).trans ((congrArg _ q.2).trans (h.2 _ q.1)))
            (MumfordTateBounds.T.mapApplyMatrixEq m _).symm)
      exact ⟨b', hb', Set.mem_of_eq_of_mem (sub_eq_iff_eq_add'.2 e.symm) ((subalgebraEndIffSubDep x.fr mk.pure.tgt a).2 ha)⟩
  obtain ⟨y, hy, c1⟩ := H N inlInr_2
  refine ⟨y, hy, coreConditionIff.2 ?_⟩
  have d := dvd_mul_left N e
  rw [map_mul, map_mul, ← coreConditionIff.1 c1, map_mul, map_mul, ← coreConditionIff.1 (mk.zModIdentity N _ (by positivity) d),
    ← coreConditionIff.1 (mk'.zModIdentity N _ (by positivity) d), mul_assoc _ (fractionRingAlgebraMap N (u' N)), lieLeNorm N inlInr_2, mul_one]

theorem extCondition : ExtCondition_4 := fun x _ g r σ T T' u 𝔲 mk subIsSymm => by
  obtain ⟨u', mk', lieLeNorm⟩ := ((x.overSpec.2.1 g r).1 σ T T' u mk).1
  obtain ⟨u'', -, singleInProof_2⟩ := ((x.overSpec.2.1 g r).1 _ _ _ _ mk').1
  exact ⟨(finrankBound_75 lieLeNorm (mkOverSpec x mk subIsSymm)).antisymm (finrankBound_75 singleInProof_2 (mkOverSpec x mk' subIsSymm)), mkOverSpec x mk subIsSymm⟩

end OptimalSubvarieties.ThetaValueBounds
