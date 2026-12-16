import P.MixedShimuraVarieties.MixedShimuraData.ConjOfAssociativeAlgebra
import P.MixedShimuraVarieties.MixedShimuraData.AevalIdentity

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.LieSubmoduleCondition
open Matrix Complex SiegelModularVarieties Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem submoduleMatrixIff {m n : Type} [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {Y : Matrix m n ℂ} :
    Y ∈ submoduleMatrix_6 ℂ U ↔ ∀ l : ℂ →ₗ[ℚ] ℚ, Y.map l ∈ U := ModelSequenceOfBlowupsCondition.aevalIdentityIffValuationBound
theorem algebraMapIff_5 {G : ℕ} {𝔩 : Lie G} {Y : matrixSymplecticGroup G ℂ} : Y ∈ OptimalSubvarieties.integralBound 𝔩 ↔ ∀ l : ℂ →ₗ[ℚ] ℚ, Y.map l ∈ 𝔩 :=
  submoduleMatrixIff (U := 𝔩.toSubmodule)
theorem toCEqMul_2 {G : ℕ} (l : ℂ →ₗ[ℚ] ℚ) (A : matrixSymplecticGroup G ℚ) (Y : matrixSymplecticGroup G ℂ) : (OptimalSubvarieties.toC A * Y).map l = A * Y.map l :=
  ModelSequenceOfBlowupsCondition.mulIdentity_771 l A Y
theorem toCEqMul {G : ℕ} (l : ℂ →ₗ[ℚ] ℚ) (A : matrixSymplecticGroup G ℚ) (Y : matrixSymplecticGroup G ℂ) : (Y * OptimalSubvarieties.toC A).map l = Y.map l * A :=
  ModelSequenceOfBlowupsCondition.mulIdentity_702 l Y A
theorem toCIdentity_21 {G : ℕ} (l : ℂ →ₗ[ℚ] ℚ) (A : matrixSymplecticGroup G ℚ) (Y : matrixSymplecticGroup G ℂ) :
    (Y * OptimalSubvarieties.toC A - OptimalSubvarieties.toC A * Y).map l = ⁅Y.map l, A⁆ := by
  rw [Ring.lie_def, ← toCEqMul_2, ← toCEqMul]
  ext; simp
theorem castInProof_5 {G : ℕ} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : (J (Fin G) R).map f = J (Fin G) S := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [J, Matrix.one_apply, apply_ite f]
theorem mapMatrixIdentity_5 {G : ℕ} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {A : matrixSymplecticGroup G R} (h : SubringIsHomogeneousOneData A) :
    SubringIsHomogeneousOneData (A.map f) := by
  have := congrArg (fun B : matrixSymplecticGroup G R => B.map f) h
  simp only [Matrix.map_add f (map_add f), Matrix.map_mul, castInProof_5, Matrix.map_zero f (map_zero f), transpose_map] at this
  exact this
theorem toCCast {G : ℕ} (l : ℂ →ₗ[ℚ] ℚ) {Y : matrixSymplecticGroup G ℂ} (h : SubringIsHomogeneousOneData Y) : SubringIsHomogeneousOneData (Y.map l) := by
  have e : J (Fin G) ℂ = OptimalSubvarieties.toC (J (Fin G) ℚ) := (castInProof_5 (Rat.castHom ℂ)).symm
  have := congrArg (fun B : matrixSymplecticGroup G ℂ => B.map l) h
  simp only [Matrix.map_add l (map_add l), e, toCEqMul_2, toCEqMul, Matrix.map_zero l (map_zero l), transpose_map] at this
  exact this

def evalIffAeval (g r : ℕ) : Lie (g + r) where
  carrier := {A | LowLieCondition A}
  zero_mem' := ⟨by simp [SubringIsHomogeneousOneData], 0, by simp⟩
  add_mem' := by
    rintro A B ⟨a, c, hc⟩ ⟨b, d, hd⟩
    refine ⟨?_, c + d, fun j => by rw [add_mulVec, hc, hd, add_smul]⟩
    unfold SubringIsHomogeneousOneData at *
    rw [transpose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, a, b, add_zero]
  smul_mem' := by
    rintro t A ⟨a, c, hc⟩
    refine ⟨?_, t * c, fun j => by rw [smul_mulVec, hc, smul_smul]⟩
    unfold SubringIsHomogeneousOneData at *
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, a, smul_zero]
  lie_mem' := by
    rintro A B ⟨a, c, hc⟩ ⟨b, d, hd⟩
    refine ⟨?_, 0, fun j => ?_⟩
    · unfold SubringIsHomogeneousOneData at *
      have a' := eq_neg_of_add_eq_zero_left a
      have b' := eq_neg_of_add_eq_zero_left b
      rw [Ring.lie_def, transpose_sub, transpose_mul, transpose_mul, sub_mul, mul_assoc, mul_assoc, a', b', mul_neg,
        mul_neg, ← mul_assoc, ← mul_assoc, a', b']
      noncomm_ring
    · rw [Ring.lie_def, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hc, hd, mulVec_smul, mulVec_smul, hc, hd,
        smul_comm, sub_self, zero_smul]

theorem subringEqFromBlocks_3 {R : Type} [Field R] (S : subalgebraInProof_3 r R) : analyticAtIdentity (0 : R) 0 (0 : subringInProof_9 g r R) S =
    fromBlocks 0 (reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 0 0 S)) 0 0 := by
  ext i j
  obtain ⟨x, rfl⟩ := (e3Impl g r).surjective i
  obtain ⟨y, rfl⟩ := (e3Impl g r).surjective j
  simp only [analyticAtIdentity, detEqFromCols, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases x with (x | x) | (x | x) <;> rcases y with (y | y) | (y | y) <;> simp [e3Impl]
theorem mulIdentitySurjectiveEq {R R' : Type} [Field R] [Field R'] (f : R → R') (h : f 0 = 0) (S : subalgebraInProof_3 r R) :
    (analyticAtIdentity (0 : R) 0 (0 : subringInProof_9 g r R) S).map f = analyticAtIdentity (0 : R') 0 (0 : subringInProof_9 g r R') (S.map f) := by
  rw [subringEqFromBlocks_3, subringEqFromBlocks_3]
  simp only [fromBlocks_map, reindex_apply, ← submatrix_map, Matrix.map_zero f h]

theorem aevalIdentity_51 {G : ℕ} (T S : Pt G) : matrixInProof_36 T * (fromBlocks 0 S 0 0 : matrixSymplecticGroup G ℂ) * matrixInProof_37 T = S := by
  simp [matrixInProof_36, matrixInProof_37, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
theorem matrixIsSymm_7 {G : ℕ} {T : Pt G} (hT : T.IsSymm) {A : matrixSymplecticGroup G ℂ} (h : SubringIsHomogeneousOneData A) : (matrixInProof_36 T * A * matrixInProof_37 T).IsSymm := by
  have e : matrixInProof_36 T = (matrixInProof_37 T)ᵀ * J (Fin G) ℂ := by
    simp [matrixInProof_36, matrixInProof_37, J, transpose_fromRows, fromCols_mul_fromBlocks, hT.eq]
  have a' : Aᵀ * J (Fin G) ℂ = -(J (Fin G) ℂ * A) := eq_neg_of_add_eq_zero_left h
  unfold Matrix.IsSymm
  rw [e, transpose_mul, transpose_mul, transpose_mul, transpose_transpose, J_transpose, ← Matrix.mul_assoc Aᵀ,
    Matrix.mul_neg, a', neg_neg]
  simp only [Matrix.mul_assoc]
def submoduleMatrix_174 (G : ℕ) : Submodule ℚ (Matrix (Fin G) (Fin G) ℚ) where
  carrier := {S | S.IsSymm}
  zero_mem' := isSymm_zero
  add_mem' a b := a.add b
  smul_mem' c _ a := a.smul c
def toFunDistBound (g r : ℕ) : Pt r →ₗ[ℂ] Pt (g + r) where
  toFun := distBound_6 g
  map_add' A B := by
    ext i j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rcases i with i | i <;> rcases j with j | j <;> simp [distBound_6]
  map_smul' c A := by
    ext i j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rcases i with i | i <;> rcases j with j | j <;> simp [distBound_6]

theorem minpolyIdentityEqAdd {T : Pt (g + r)} (hT : T.IsSymm) : minpolyIdentity (evalIffAeval g r) T = (g + r) * (g + r + 1) / 2 := by
  refine ModelSequenceOfBlowupsCondition.finrankEqAdd_4 _ _ fun x => ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨A, hA, rfl⟩ := hy
      exact matrixIsSymm_7 hT (mapMatrixIdentity_5 (Rat.castHom ℂ) hA.1)
    | zero => exact isSymm_zero
    | add a b _ _ ha hb => exact ha.add hb
    | smul c a _ ha => exact ha.smul c
  · have h' : x ∈ submoduleMatrix_6 ℂ (submoduleMatrix_174 (g + r)) := submoduleMatrixIff.2 fun l => h.map l
    refine Submodule.span_mono ?_ h'
    rintro _ ⟨S, hS, rfl⟩
    refine ⟨fromBlocks 0 S 0 0, ⟨?_, 0, fun j => ?_⟩, ?_⟩
    · have hS' : Sᵀ = S := hS
      simp [SubringIsHomogeneousOneData, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, hS']
    · ext i
      rcases i with i | i <;> simp [low]
    · simp only [OptimalSubvarieties.toC, fromBlocks_map, Matrix.map_zero _ (Rat.cast_zero (α := ℂ)), aevalIdentity_51]

theorem minpolyIdentityEqFinrank (m1 : SubringSubalgebraCondition) (𝔲 : Sub r) (T : Pt (g + r)) : minpolyIdentity (detNeAlgebraMap g 𝔲) T = Module.finrank ℚ 𝔲 := by
  have ev : ∀ S : subalgebraInProof_3 r ℚ, (matrixInProof_36 T * (OptimalSubvarieties.toC (analyticAtIdentity 0 0 (0 : subringInProof_9 g r ℚ) S) : matrixSymplecticGroup (g + r) ℂ) : Matrix (Fin (g + r)) (idealMvPowerSeries_2 (g + r)) ℂ) * matrixInProof_37 T =
      toFunDistBound g r (S.map Rat.cast) := fun S => by
    rw [OptimalSubvarieties.toC, mulIdentitySurjectiveEq _ Rat.cast_zero, subringEqFromBlocks_3, aevalIdentity_51]; rfl
  have e : (fun A : matrixSymplecticGroup (g + r) ℚ => (matrixInProof_36 T * OptimalSubvarieties.toC A : Matrix (Fin (g + r)) (idealMvPowerSeries_2 (g + r)) ℂ) * matrixInProof_37 T) '' (detNeAlgebraMap g 𝔲 : Set (matrixSymplecticGroup (g + r) ℚ)) =
      toFunDistBound g r '' ((fun A : subalgebraInProof_3 r ℚ => A.map (Rat.cast : ℚ → ℂ)) '' (𝔲 : Set (subalgebraInProof_3 r ℚ))) := by
    ext Y
    constructor
    · rintro ⟨A, hA, rfl⟩
      obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
      exact ⟨_, ⟨S, hS, rfl⟩, (ev S).symm⟩
    · rintro ⟨_, ⟨S, hS, rfl⟩, rfl⟩
      exact ⟨_, ((m1 g r).2.2.1 𝔲 _).2 ⟨S, hS, rfl⟩, ev S⟩
  have hi : Function.Injective (toFunDistBound g r) := fun S S' h => by
    ext i j
    simpa [toFunDistBound, distBound_6] using congrFun (congrFun h (Fin.natAdd g i)) (Fin.natAdd g j)
  rw [minpolyIdentity, e, Submodule.span_image, ← (Submodule.equivMapOfInjective _ hi _).finrank_eq]
  exact ModelSequenceOfBlowupsCondition.finrankEqCard 𝔲
theorem integralBoundIffSubmoduleMatrix (m1 : SubringSubalgebraCondition) (𝔲 : Sub r) (Y : matrixSymplecticGroup (g + r) ℂ) :
    Y ∈ OptimalSubvarieties.integralBound (detNeAlgebraMap g 𝔲) ↔ ∃ S ∈ submoduleMatrix_6 ℂ 𝔲, Y = analyticAtIdentity 0 0 0 S := by
  have lin : ∀ (t : ℂ) (S S' : subalgebraInProof_3 r ℂ), analyticAtIdentity 0 0 (0 : subringInProof_9 g r ℂ) S + t • analyticAtIdentity 0 0 0 S' = analyticAtIdentity 0 0 0 (S + t • S') :=
    fun t S S' => by simpa using ((m1 g r).1 ℂ 0 0 t 0 0 0 0 S S').1
  have z : analyticAtIdentity (0 : ℂ) 0 (0 : subringInProof_9 g r ℂ) 0 = 0 := by rw [subringEqFromBlocks_3]; simp
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
      exact ⟨_, Submodule.subset_span ⟨S, hS, rfl⟩, mulIdentitySurjectiveEq _ Rat.cast_zero S⟩
    | zero => exact ⟨0, zero_mem _, z.symm⟩
    | add a b _ _ ha hb =>
      obtain ⟨S, hS, rfl⟩ := ha
      obtain ⟨S', hS', rfl⟩ := hb
      exact ⟨S + S', add_mem hS hS', by simpa using lin 1 S S'⟩
    | smul c a _ ha =>
      obtain ⟨S, hS, rfl⟩ := ha
      exact ⟨c • S, Submodule.smul_mem _ _ hS, by simpa [z] using lin c 0 S⟩
  · rintro ⟨S, hS, rfl⟩
    exact algebraMapIff_5.2 fun l => ((m1 g r).2.2.1 𝔲 _).2 ⟨_, submoduleMatrixIff.1 hS l, mulIdentitySurjectiveEq _ (map_zero l) S⟩

theorem sInfIff {G : ℕ} {𝒮 : Set (Lie G)} {A : matrixSymplecticGroup G ℚ} : A ∈ sInf 𝒮 ↔ ∀ 𝔥 ∈ 𝒮, A ∈ 𝔥 :=
  ⟨fun h _ h' => (sInf_le h' :) h, fun h => (le_sInf fun 𝔥 h' => LieSubalgebra.lieSpan_le.2
    (Set.singleton_subset_iff.2 (h 𝔥 h')) : LieSubalgebra.lieSpan ℚ _ {A} ≤ sInf 𝒮) (LieSubalgebra.subset_lieSpan rfl)⟩

theorem spanIdentityMatrix_2 (l1 : coefficientNormImpl) (m1 : SubringSubalgebraCondition) (maxLeMaxRightMap : MorGtIsSymmCondition) (modelInProof : DetMatrixCondition) : LieIntegralBoundCondition := by
  intro g r
  have spanIdentity_13 : ∀ T ∈ detEqUniv g r, SubringIsHomogeneousOneData (matrixInProof_12 (ofRealIdentity (rankLeMinpoly T))) := fun T hT => mapMatrixIdentity_5 ofRealHom ((l1 g).1 _ hT.2).2.1
  have gp : ∀ T ∈ detEqUniv g r, grImpl T ∈ OptimalSubvarieties.integralBound (evalIffAeval g r) := fun T hT => by
    obtain ⟨h1, h2⟩ := ((m1 g r).2.1 ℂ (grImpl T) I).2 ⟨_, _, _, spanIdentity_13 T hT,
      ((((maxLeMaxRightMap g r).1 T hT).2.1.smul _).sub ((((m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.map _).smul _)), (modelInProof g r T hT).2.2.1⟩
    refine algebraMapIff_5.2 fun l => ⟨toCCast l h1, l (-I), fun j => funext fun a => ?_⟩
    have := congrFun (h2 j) a
    simp only [low, mulVec_single_one, col_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    rw [Matrix.map_apply, this]
    by_cases e : a = .inl (Fin.natAdd g j)
    · subst e; simp
    · simp [e]
  have md' : ∀ 𝔥 : Lie (g + r), ∀ T, T ∈ submoduleSpanInProof_5 𝔥 ↔ T ∈ detEqUniv g r ∧ grImpl T ∈ OptimalSubvarieties.integralBound 𝔥 := fun 𝔥 T =>
    and_congr_right fun hT => ⟨fun ⟨A, h, h'⟩ => ((modelInProof g r T hT).2.1 A).1 h' ▸ h,
      fun h => ⟨_, h, ((modelInProof g r T hT).2.1 _).2 rfl⟩⟩
  have mono : ∀ {𝔩 𝔨 : Lie (g + r)}, 𝔩 ≤ 𝔨 → ∀ {Y}, Y ∈ OptimalSubvarieties.integralBound 𝔩 → Y ∈ OptimalSubvarieties.integralBound 𝔨 := fun h _ y =>
    algebraMapIff_5.2 fun l => h (algebraMapIff_5.1 y l)
  refine ⟨fun 𝒮 => ?_, ⟨evalIffAeval g r, fun _ => Iff.rfl, fun T hT => ⟨⟨hT, fun _ h => h, gp T hT⟩, ?_, minpolyIdentityEqAdd hT.1⟩⟩,
    fun T hT => ?_⟩
  · ext Y
    simp only [Submodule.mem_iInf, algebraMapIff_5, sInfIff]
    exact ⟨fun h 𝔥 h' l => h l 𝔥 h', fun h l 𝔥 h' => h 𝔥 h' l⟩
  · exact Set.ext fun T' => ⟨fun h => h.1, fun h => ⟨h, sub_mem (gp T' h) (gp T hT)⟩⟩
  have le : ∀ 𝔥, grImpl T ∈ OptimalSubvarieties.integralBound 𝔥 → OptimalSubvarieties.subDep T ≤ 𝔥 := fun 𝔥 h => sInf_le h
  have idealIdentity : grImpl T ∈ OptimalSubvarieties.integralBound (OptimalSubvarieties.subDep T) := algebraMapIff_5.2 fun l => sInfIff.2 fun 𝔥 h => algebraMapIff_5.1 h l
  refine ⟨⟨hT, fun A h => le _ (gp T hT) h, idealIdentity⟩, le, fun 𝔥 h => ⟨⟨hT, h.2.1, fun A hA => algebraMapIff_5.2 fun l => ?_⟩, ?_⟩,
    fun 𝔩 h => ⟨fun n => le _ (algebraMapIff_5.2 fun l => ?_), fun n => ⟨hT, h, fun A hA => algebraMapIff_5.2 fun l => ?_⟩⟩,
    fun 𝔥 h => ⟨𝔥 ⊓ evalIffAeval g r, ⟨hT, fun _ a => a.2, ?_⟩, ?_⟩, fun 𝔲 hu => ?_⟩
  · rw [toCIdentity_21]; exact 𝔥.lie_mem (algebraMapIff_5.1 h.2.2 l) hA
  · ext T'
    rw [md']
    exact and_congr_right fun _ => ⟨fun a => by simpa using add_mem a h.2.2, fun a => sub_mem a h.2.2⟩
  · exact (𝔩.mem_normalizer_iff _).2 fun A hA => toCIdentity_21 l A _ ▸ algebraMapIff_5.1 (n.2.2 A hA) l
  · rw [toCIdentity_21]; exact (𝔩.mem_normalizer_iff _).1 (n (algebraMapIff_5.1 idealIdentity l)) A hA
  · exact algebraMapIff_5.2 fun l => ⟨algebraMapIff_5.1 ((md' _ _).1 h).2 l, algebraMapIff_5.1 (gp T hT) l⟩
  · ext T'
    rw [md', md']
    exact and_congr_right fun h' => ⟨mono inf_le_left, fun a => algebraMapIff_5.2 fun l => ⟨algebraMapIff_5.1 a l, algebraMapIff_5.1 (gp T' h') l⟩⟩
  have up : detNeAlgebraMap g 𝔲 ≤ evalIffAeval g r := fun A hA => by
    obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
    obtain ⟨h1, h2⟩ := ((m1 g r).2.1 ℚ _ 0).2 ⟨0, 0, S, by simp [SubringIsHomogeneousOneData], hu S hS, rfl⟩
    exact ⟨h1, _, h2⟩
  have sub : ∀ (a a' : matrixSymplecticGroup g ℂ) (v v' : subringInProof_9 g r ℂ) (S S' : subalgebraInProof_3 r ℂ),
      analyticAtIdentity I a v S - analyticAtIdentity I a' v' S' = analyticAtIdentity 0 (a - a') (v - v') (S - S') := fun a a' v v' S S' => by
    simpa [sub_eq_add_neg] using ((m1 g r).1 ℂ I I (-1) a a' v v' S S').1
  obtain ⟨p1, p2, -, primrecGtPair⟩ := (maxLeMaxRightMap g r).1 T hT
  refine ⟨⟨hT, fun A h => sup_le (le _ (gp T hT)) up h, mono le_sup_left idealIdentity⟩, ⟨hT, up, fun A hA => ?_⟩,
    minpolyIdentityEqFinrank m1 𝔲 T, Set.ext fun T' => ⟨fun ⟨hT', h⟩ => ?_, ?_⟩⟩
  · obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
    rw [OptimalSubvarieties.toC, mulIdentitySurjectiveEq _ Rat.cast_zero, (modelInProof g r T hT).2.2.1,
      ((m1 g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2 (spanIdentity_13 T hT) (by simp [SubringIsHomogeneousOneData])]
    exact (integralBoundIffSubmoduleMatrix m1 𝔲 _).2 ⟨-((2 * I) • S.map Rat.cast),
      neg_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨S, hS, rfl⟩)), by simp [bkImpl]⟩
  · obtain ⟨S, hS, e⟩ := (integralBoundIffSubmoduleMatrix m1 𝔲 _).1 h
    rw [(modelInProof g r T hT).2.2.1, (modelInProof g r T' hT').2.2.1, sub, ((m1 g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.1] at e
    obtain ⟨-, e1, e2, e3Impl⟩ := e
    have t1 : rankLeMinpoly T' = rankLeMinpoly T := (l1 g).2.1 hT'.2 hT.2 (by
      ext i j
      exact ofReal_injective (congrFun (congrFun (sub_eq_zero.1 e1) i) j))
    have t2 : morGt T' = morGt T := by
      ext i j
      simpa [matrixInProof_12] using congrArg im (congrFun (congrFun (sub_eq_zero.1 e2) i) j)
    rw [t1, t2, sub_sub_sub_cancel_right, ← smul_sub] at e3Impl
    refine ⟨(2 * I)⁻¹ • S, Submodule.smul_mem _ _ hS, ?_⟩
    rw [primrecGtPair, ← e3Impl, smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero I_ne_zero), one_smul, add_sub_cancel, ← t1, ← t2]
    exact ((maxLeMaxRightMap g r).1 T' hT').1.symm
  · rintro ⟨S, hS, rfl⟩
    have hs : S.IsSymm := by
      ext i j
      refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun l => ?_)
      rw [map_sub]
      exact sub_eq_zero.2 ((hu _ (submoduleMatrixIff.1 hS l)).apply i j)
    obtain ⟨q1Impl, q2Impl, q3Impl, q4Impl, -⟩ := (maxLeMaxRightMap g r).2.1 (rankLeMinpoly T) hT.2 (morGt T) _ (p2.add hs)
    rw [← primrecGtPair] at q1Impl q2Impl q3Impl q4Impl
    refine ⟨q1Impl, (integralBoundIffSubmoduleMatrix m1 𝔲 _).2 ⟨(2 * I) • S, Submodule.smul_mem _ _ hS, ?_⟩⟩
    rw [(modelInProof g r T hT).2.2.1, (modelInProof g r _ q1Impl).2.2.1, sub, q2Impl, q3Impl, q4Impl, sub_self, sub_self, sub_sub_sub_cancel_right,
      ← smul_sub, add_sub_cancel_left]

theorem coefficientNormMap : DomIntegralIdentityFinFaceData → OptimalSubvarieties.SubringSubalgebraCondition → OptimalSubvarieties.CharZeroSymplecticGroupCondition → OptimalSubvarieties.MorGtIsSymmCondition → OptimalSubvarieties.DetMatrixCondition → OptimalSubvarieties.LieIntegralBoundCondition :=
  fun G m1 _ maxLeMaxRightMap modelInProof => spanIdentityMatrix_2 G.f.coefficientNormInProof_4 m1 maxLeMaxRightMap modelInProof

end OptimalSubvarieties.LieSubmoduleCondition
