import P.MumfordTateHeights.EffectiveLieBounds.PairEqInt
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.EffectiveLieBounds
open Matrix Complex SiegelModularVarieties NumberField
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast sInfAlg AlgImpl rtImpl IsSymmSubCondition LieTCondition SubValuationSubringCondition ArtinLSeriesCarrier SubNumberFieldCondition NumberFieldSubCondition submoduleField subInProof_28 ht submoduleInProof_3 NotInPrimeSubalgebraCondition IsAlgebraicValuationCondition MvPolynomialAevalCondition SubNumberFieldCondition_2 kroneckerMapTraceEnd ValuationCondition_3 DimFinrankCondition PrimrecConstCondition idealSpan_2)
open OptimalSubvarieties.ThetaValueBounds (SubmoduleMatrixCondition valuationLePow Ext PolynomialMonicCondition OnePointCenterInvariantCondition SubmoduleSubmonoidMatrixCondition NumberFieldFiniteDimensional MatrixSubmoduleMatrixCondition)
open OptimalSubvarieties.ThetaGaloisOrbits.G (matrixInProof_23 submoduleMatrixMembership vMembership_3 submoduleMatrixIff aMemU submoduleMatrixMembership_2 lieInProof_8 wMembership normalizerIffMul_2 ddImpl atTopElim pp ConeCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

def totalDegreeIffEval {R : Type} [CommRing R] (f : Fin g₀ → Fin g) : matrixSymplecticGroup g R →ₗ[R] matrixSymplecticGroup g₀ R where
  toFun A := A.submatrix (Sum.map f f) (Sum.map f f)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem toFinsetIdentity_2 {R : Type} [CommRing R] (f : Fin g₀ → Fin g) (A : matrixSymplecticGroup g R) : totalDegreeIffEval f A = (evalEqZero_2 R f)ᵀ * A * evalEqZero_2 R f := by
  rw [mulEqSubmatrix_3, mulEqSubmatrix]; rfl
theorem aIdentity_75 {R : Type} [CommRing R] {f : Fin g₀ → Fin g} (hf : Function.Injective f) (A : matrixSymplecticGroup g₀ R) :
    totalDegreeIffEval f (up f A) = A := (toFinsetIdentity_2 _ _).trans (mulEqA_2 hf A)
theorem mulIdentity_767 {R : Type} [Field R] (f : Fin g₀ → Fin g) (c : R) (a : matrixSymplecticGroup g R) (v : OptimalSubvarieties.subringInProof_9 g r R) (S : subalgebraInProof_3 r R) :
    totalDegreeIffEval (ih r f) (analyticAtIdentity c a v S) = analyticAtIdentity c (totalDegreeIffEval f a) ((evalEqZero_2 R f)ᵀ * v) S := by
  have e : ∀ x, Sum.map (ih r f) (ih r f) (e3Impl g₀ r x) = e3Impl g r (Sum.map (Sum.map f f) id x) := by
    rintro ((x | x) | x | x) <;> simp [e3Impl, ih]
  have w : ((evalEqZero_2 R f)ᵀ * v)ᵀ * J (Fin g₀) R = (vᵀ * J (Fin g) R).submatrix id (Sum.map f f) := by
    rw [← mulEqSubmatrix_3, transpose_mul, transpose_transpose, Matrix.mul_assoc, Matrix.mul_assoc, mulIdentity_137]
  ext x y
  obtain ⟨x, rfl⟩ := (e3Impl g₀ r).surjective x
  obtain ⟨y, rfl⟩ := (e3Impl g₀ r).surjective y
  change analyticAtIdentity c a v S _ _ = _
  rw [e, e, analyticAtIdentity, analyticAtIdentity, fromBlocksIdentity_4, fromBlocksIdentity_4, w, mulEqSubmatrix]
  rcases x with x | x | x <;> rcases y with y | y | y <;> rfl
theorem mulIdentityMatrixEq_3 {R : Type} [Field R] {f : Fin g₀ → Fin g} {h : Fin g₁ → Fin g} (d : ∀ a b, f a ≠ h b) (c : R)
    (a : matrixSymplecticGroup g₁ R) (v : OptimalSubvarieties.subringInProof_9 g₁ r R) (S : subalgebraInProof_3 r R) : totalDegreeIffEval (ih r f) (up (ih r h) (analyticAtIdentity c a v S)) = analyticAtIdentity c 0 0 S := by
  rw [mulIdentity_155, mulIdentity_767, toFinsetIdentity_2, up, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mulEqZero_5 d]
  simp
theorem toCIdentity_25 (f : Fin g₀ → Fin g) (A : matrixSymplecticGroup g ℚ) : totalDegreeIffEval f (OptimalSubvarieties.toC A) = OptimalSubvarieties.toC (totalDegreeIffEval f A) := rfl
theorem toAddMonoidHomToCIdentityEq (l : ℂ →ₗ[ℚ] ℚ) (c : ℂ) (a : matrixSymplecticGroup g ℂ) (v : OptimalSubvarieties.subringInProof_9 g r ℂ) (S : subalgebraInProof_3 r ℂ) :
    (analyticAtIdentity c a v S).map l = analyticAtIdentity (l c) (a.map l) (v.map l) (S.map l) := mulIdentitySurjectiveEq c a v S l.toAddMonoidHom
theorem toCIdentity_4 (c : ℚ) (a : matrixSymplecticGroup g ℚ) (v : OptimalSubvarieties.subringInProof_9 g r ℚ) (S : subalgebraInProof_3 r ℚ) :
    OptimalSubvarieties.toC (analyticAtIdentity c a v S) = analyticAtIdentity (c : ℂ) (matrixInProof_23 ℂ a) (matrixInProof_23 ℂ v) (matrixInProof_23 ℂ S) := mulIdentitySurjectiveEq c a v S (Rat.castHom ℂ).toAddMonoidHom
theorem isSymmInProof_3 {K : Type} [Field K] [CharZero K] {𝔲 : Sub r} (h : IsSymmSubCondition 𝔲) {S : subalgebraInProof_3 r K} (x : S ∈ submoduleMatrix_6 K 𝔲) : S.IsSymm := by
  induction x using Submodule.span_induction with
  | mem x hx => obtain ⟨A, hA, rfl⟩ := hx; exact (h A hA).map _
  | zero => exact isSymm_zero
  | add x y _ _ a b => exact a.add b
  | smul c x _ a => exact a.smul c
theorem submoduleMatrixBound_2 {K m n : Type} [Field K] {U V : Submodule ℚ (Matrix m n ℚ)} (h : U ≤ V) : submoduleMatrix_6 K U ≤ submoduleMatrix_6 K V :=
  Submodule.span_mono (Set.image_mono h)
theorem castAddNeNatAdd (a : Fin g₀) (b : Fin g₁) : Fin.castAdd g₁ a ≠ Fin.natAdd g₀ b := fun e => by
  have := congrArg Fin.val e
  have := a.2
  simp at *; omega
theorem castAddDistinct {f : Fin g₀ → Fin g} {h : Fin g₁ → Fin g} (d : ∀ a b, f a ≠ h b) (a : Fin g₀) (b : Fin (g₁ + r)) :
    (Fin.castAdd r ∘ f) a ≠ ih r h b := by
  induction b using Fin.addCases
  · simpa [ih] using d _ _
  · simpa [ih] using castAddNeNatAdd _ _

section
variable (E : Ext)
include E
theorem isUnitIff {𝔲 : Sub r} {A : matrixSymplecticGroup (g + r) ℚ} : A ∈ detNeAlgebraMap g 𝔲 ↔ ∃ S ∈ 𝔲, A = analyticAtIdentity 0 0 0 S := (E.matrixIdentity_5.1 g r).2.2.1 𝔲 A
theorem integralBoundIffSubmoduleMatrix {𝔲 : Sub r} {Y : matrixSymplecticGroup (g + r) ℂ} : Y ∈ OptimalSubvarieties.integralBound (detNeAlgebraMap g 𝔲) ↔ ∃ S ∈ submoduleMatrix_6 ℂ 𝔲, Y = analyticAtIdentity 0 0 0 S := by
  refine ⟨fun h => ?_, fun ⟨S, x, e⟩ => algebraMapIff_5.2 fun l => (isUnitIff E).2 ⟨_, submoduleMatrixIff.1 x l, by rw [e, toAddMonoidHomToCIdentityEq]; simp⟩⟩
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, a, rfl⟩ := hx
    obtain ⟨S, s, rfl⟩ := (isUnitIff E).1 a
    exact ⟨_, submoduleMatrixMembership s, by rw [toCIdentity_4]; simp⟩
  | zero => exact ⟨0, zero_mem _, (subringEqZero E.matrixIdentity_5.1).symm⟩
  | add x y _ _ a b =>
    obtain ⟨S, s, rfl⟩ := a
    obtain ⟨S', s', rfl⟩ := b
    exact ⟨_, add_mem s s', by simp [addIdentity_33 _ _ _ _ _ _ _ _ E.matrixIdentity_5.1]⟩
  | smul c x _ a =>
    obtain ⟨S, s, rfl⟩ := a
    exact ⟨_, Submodule.smul_mem _ c s, by simp [mulIdentity_42 _ _ _ _ _ E.matrixIdentity_5.1]⟩
theorem shift {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) {S : Pt r} (hS : S.IsSymm) : T + distBound_6 g S ∈ detEqUniv g r ∧
    rankLeMinpoly (T + distBound_6 g S) = rankLeMinpoly T ∧ morGt (T + distBound_6 g S) = morGt T ∧ ssImpl (T + distBound_6 g S) = ssImpl T + S ∧
    grImpl (T + distBound_6 g S) = grImpl T + analyticAtIdentity 0 0 0 ((2 * I) • S) := by
  obtain ⟨m1, -, maxLeMaxRightMap, modelInProof, -⟩ := E.matrixIdentity_5
  obtain ⟨-, a, -, b⟩ := (maxLeMaxRightMap g r).1 T hT
  obtain ⟨c, d, e, f, -⟩ := (maxLeMaxRightMap g r).2.1 (rankLeMinpoly T) hT.2 (morGt T) _ (a.add hS)
  rw [b]
  refine ⟨c, d, e, f, ?_⟩
  rw [(modelInProof g r _ c).2.2.1, (modelInProof g r T hT).2.2.1, addIdentity_33 _ _ _ _ _ _ _ _ m1, d, e, f]
  simp only [add_zero, smul_add]
  congr 1
  abel
theorem polynomialEqEval {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) {S : Pt r} (hS : S.IsSymm) :
    ∃ X ∈ detEqUniv g r, grImpl X = grImpl T + analyticAtIdentity 0 0 0 S := by
  obtain ⟨a, -, -, -, b⟩ := shift E hT (hS.smul (2 * I)⁻¹)
  exact ⟨_, a, by rw [b, smul_inv_smul₀ (by simp)]⟩
theorem isSymmEqMatrix_2 {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) : ∃ v S, S.IsSymm ∧ grImpl T = analyticAtIdentity I (matrixInProof_12 (ofRealIdentity (rankLeMinpoly T))) v S ∧
    grImpl T - I • OptimalSubvarieties.toC (submatrixIdentity_2 g r) = analyticAtIdentity 0 (matrixInProof_12 (ofRealIdentity (rankLeMinpoly T))) v S := by
  obtain ⟨m1, -, maxLeMaxRightMap, modelInProof, -⟩ := E.matrixIdentity_5
  refine ⟨_, _, ?_, (modelInProof g r T hT).2.2.1, ?_⟩
  · exact (((maxLeMaxRightMap g r).1 T hT).2.1.smul _).sub ((((m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.map _).smul _)
  · rw [(modelInProof g r T hT).2.2.1, submatrixIdentity_2, toCIdentity_4, mulIdentity_42 _ _ _ _ _ m1, existsAevalCompAevalApply _ _ _ _ _ _ _ _ m1]
    simp
variable {𝔨 : Lie g} {B : Submodule ℚ (OptimalSubvarieties.subringInProof_9 g r ℚ)} {L : Sub r} (t : ConstVarSaturationData 𝔨 B L)
include t
theorem mk_iff {ε : Bool} {A : matrixSymplecticGroup (g + r) ℚ} : A ∈ mk ε 𝔨 B L ↔
    ∃ c, (ε = false → c = 0) ∧ ∃ a ∈ 𝔨, ∃ v ∈ B, ∃ S ∈ L, A = analyticAtIdentity c a v S := ((E.matrixIdentity_5.1 g r).2.2.2 ε 𝔨 B L t).1 A
theorem iffMkIffToC {A : matrixSymplecticGroup (g + r) ℚ} : A ∈ mk false 𝔨 B L ↔ ∃ a ∈ 𝔨, ∃ v ∈ B, ∃ S ∈ L, A = analyticAtIdentity 0 a v S :=
  (mk_iff E t).trans ⟨fun ⟨_, h, x⟩ => h rfl ▸ x, fun x => ⟨0, fun _ => rfl, x⟩⟩
theorem toCMemIntegralBound_4 {T : Pt (g + r)} (h : OptimalSubvarieties.IntegralIdentityLogCondition (mk true 𝔨 B L) T) :
    grImpl T - I • OptimalSubvarieties.toC (submatrixIdentity_2 g r) ∈ OptimalSubvarieties.integralBound (mk false 𝔨 B L) := algebraMapIff_5.2 fun l => by
  obtain ⟨v, S, -, a, b⟩ := isSymmEqMatrix_2 E h.1
  obtain ⟨c, -, a', x, v', y, S', z, e⟩ := (mk_iff E t).1 (algebraMapIff_5.1 h.2.2 l)
  rw [a, toAddMonoidHomToCIdentityEq, bIdentity_2 _ _ _ _ _ _ _ _ E.matrixIdentity_5.1] at e
  rw [b, toAddMonoidHomToCIdentityEq, e.2.1, e.2.2.1, e.2.2.2, map_zero]
  exact (iffMkIffToC E t).2 ⟨_, x, _, y, _, z, rfl⟩
theorem lieInProof_24 {G : ℕ} {f : Fin g₀ → Fin G} {h : Fin g → Fin G} (hh : Function.Injective h) (d : ∀ a b, f a ≠ h b) :
    ConeConditionCastAddCondition f (lieInProof_16 (ih r h) (mk false 𝔨 B L)) := fun n y => by
  obtain ⟨n, y1Impl, rfl⟩ := (lieIff_3 (injectiveInProof_35 hh)).1 y
  clear y
  obtain ⟨a, x, v, y, S, z, rfl⟩ := (iffMkIffToC E t).1 y1Impl
  have k : ConeCondition 0 (analyticAtIdentity 0 a v S) := by simpa using coneCondition_8 0 a v S E.matrixIdentity_5.1 (t.1 a x) (t.2.1 S z)
  have b := ((E.matrixIdentity_5.1 g r).1 ℚ 0 1 0 a 0 v 0 S 0).2.2.2.2 (t.1 a x) ThetaGaloisOrbits.G.filterUpwardsEventuallyGeAtTopGt
  rw [ofFnIdentity_2, mul_sub, sub_mul, k.2, k.p] at b
  refine ⟨coneCondition_7 hh k, (lieIff_3 (injectiveInProof_35 hh)).2 ⟨_, (iffMkIffToC E t).2 ⟨0, zero_mem _, v, y, _, L.smul_mem 2 z, rfl⟩, ?_⟩,
    by simp [up, ← Matrix.mul_assoc, mulEqZero_5 (castAddDistinct d)],
    by simp [up, Matrix.mul_assoc, mulEqZero_5 fun x y => (castAddDistinct d y x).symm]⟩
  rw [mulIdentity_506 (subalgebraInProof_109 hh), mulIdentity_436 (subalgebraInProof_109 hh), ← updateIdentity_3, add_comm (atTopElim g r ℚ * _)]
  simpa [bkImpl] using congrArg (up (ih r h)) b
theorem integralBoundMembership_13 {G : ℕ} {f : Fin g₀ → Fin G} {h : Fin g → Fin G} (hh : Function.Injective h) (d : ∀ a b, f a ≠ h b)
    {n : matrixSymplecticGroup (G + r) ℂ} (y : n ∈ OptimalSubvarieties.integralBound (lieInProof_16 (ih r h) (mk false 𝔨 B L))) : totalDegreeIffEval (ih r f) n ∈ OptimalSubvarieties.integralBound (detNeAlgebraMap g₀ L) :=
  vMembership_14 (totalDegreeIffEval (ih r f)) (OptimalSubvarieties.integralBound (detNeAlgebraMap g₀ L)) (fun A x => by
    obtain ⟨n, y, rfl⟩ := (lieIff_3 (injectiveInProof_35 hh)).1 x
    obtain ⟨a, -, v, -, S, z, rfl⟩ := (iffMkIffToC E t).1 y
    rw [toCIdentity_25, mulIdentityMatrixEq_3 d]
    exact toCMemIntegralBound_2 ((isUnitIff E).2 ⟨S, z, rfl⟩)) y
omit t in
theorem toSubmoduleInProof_5 {N : ℕ} (t : ToSubmoduleLieCondition N 𝔨 B L) : SubmoduleSpanCondition (mk false 𝔨 B L).toSubmodule N := fun A x0 => by
  obtain ⟨a, x, v, y, S, z, rfl⟩ := (iffMkIffToC E t.1).1 x0
  let φ : (matrixSymplecticGroup g ℚ × OptimalSubvarieties.subringInProof_9 g r ℚ × subalgebraInProof_3 r ℚ) →ₗ[ℚ] matrixSymplecticGroup (g + r) ℚ := ⟨⟨fun p => analyticAtIdentity 0 p.1 p.2.1 p.2.2, fun p q => by
    simp [addIdentity_33 _ _ _ _ _ _ _ _ E.matrixIdentity_5.1]⟩, fun c p => by simp [mulIdentity_42 _ _ _ _ _ E.matrixIdentity_5.1]⟩
  have key : ∀ (a : matrixSymplecticGroup g ℤ) (v : OptimalSubvarieties.subringInProof_9 g r ℤ) (S : subalgebraInProof_3 r ℤ), (∀ i j, |a i j| ≤ N) → (∀ i j, |v i j| ≤ N) →
      (∀ i j, |S i j| ≤ N) → ∃ C : matrixSymplecticGroup (g + r) ℤ, (∀ i j, |C i j| ≤ N) ∧ C.map (Int.cast : ℤ → ℚ) =
        analyticAtIdentity 0 (a.map Int.cast) (v.map Int.cast) (S.map Int.cast) := fun a v S ha hvImpl hS => by
    refine ⟨reindex (e3Impl g r) (e3Impl g r) (fromBlocks a (fromCols 0 v) (fromRows (-(vᵀ * J (Fin g) ℤ)) 0)
      (fromBlocks 0 S 0 0)), fun x y => ?_, Matrix.ext fun x y => ?_⟩
    all_goals
      obtain ⟨x, rfl⟩ := (e3Impl g r).surjective x
      obtain ⟨y, rfl⟩ := (e3Impl g r).surjective y
      simp only [analyticAtIdentity, fromBlocksIdentity_4, map_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
      rcases x with x | x | x <;> rcases y with (y | y) | y | y <;> simp [J, mul_apply, one_apply, ha, hvImpl, hS]
  have e : analyticAtIdentity 0 a v S = φ (a, 0, 0) + φ (0, v, 0) + φ (0, 0, S) := by rw [← map_add, ← map_add]; simp [φ]
  rw [e]
  refine add_mem (add_mem (submoduleIdentity_11 (φ ∘ₗ .inl ℚ _ _) ?_ (t.2.1 x))
    (submoduleIdentity_11 (φ ∘ₗ .inr ℚ _ _ ∘ₗ .inl ℚ _ _) ?_ (t.2.2.1 y))) (submoduleIdentity_11 (φ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _) ?_ (t.2.2.2 z))
  · rintro _ ⟨x, C, c, rfl⟩
    exact Submodule.subset_span ⟨(iffMkIffToC E t.1).2 ⟨_, x, 0, zero_mem _, 0, zero_mem _, rfl⟩,
      by simpa [φ] using key C 0 0 c (by simp) (by simp)⟩
  · rintro _ ⟨x, C, c, rfl⟩
    exact Submodule.subset_span ⟨(iffMkIffToC E t.1).2 ⟨0, zero_mem _, _, x, 0, zero_mem _, rfl⟩,
      by simpa [φ] using key 0 C 0 (by simp) c (by simp)⟩
  · rintro _ ⟨x, C, c, rfl⟩
    exact Submodule.subset_span ⟨(iffMkIffToC E t.1).2 ⟨0, zero_mem _, 0, zero_mem _, _, x, rfl⟩,
      by simpa [φ] using key 0 0 C (by simp) (by simp) c⟩
end

end OptimalSubvarieties.EffectiveLieBounds
