import P.MumfordTateHeights.EffectiveLieBounds.SubringSubalgebra
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.EffectiveLieBounds
open Matrix Complex SiegelModularVarieties NumberField
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast sInfAlg AlgImpl rtImpl IsSymmSubCondition LieTCondition SubValuationSubringCondition ArtinLSeriesCarrier SubNumberFieldCondition NumberFieldSubCondition submoduleField subInProof_28 ht submoduleInProof_3 NotInPrimeSubalgebraCondition IsAlgebraicValuationCondition MvPolynomialAevalCondition SubNumberFieldCondition_2 kroneckerMapTraceEnd ValuationCondition_3 DimFinrankCondition PrimrecConstCondition idealSpan_2)
open OptimalSubvarieties.ThetaValueBounds (SubmoduleMatrixCondition valuationLePow Ext PolynomialMonicCondition OnePointCenterInvariantCondition SubmoduleSubmonoidMatrixCondition NumberFieldFiniteDimensional MatrixSubmoduleMatrixCondition)
open OptimalSubvarieties.ThetaGaloisOrbits.G (matrixInProof_23 submoduleMatrixMembership vMembership_3 submoduleMatrixIff aMemU submoduleMatrixMembership_2 lieInProof_8 wMembership normalizerIffMul_2 ddImpl atTopElim pp ConeCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

section
variable {f : Fin g₀ → Fin g}
theorem algebraMapIff_5 {𝔩 : Lie g} {Y : matrixSymplecticGroup g ℂ} : Y ∈ OptimalSubvarieties.integralBound 𝔩 ↔ ∀ l : ℂ →ₗ[ℚ] ℚ, Y.map l ∈ 𝔩 := submoduleMatrixIff (U := 𝔩.toSubmodule)
theorem integralBoundBound_2 {𝔩 𝔨 : Lie g} (h : 𝔩 ≤ 𝔨) {Y : matrixSymplecticGroup g ℂ} (y : Y ∈ OptimalSubvarieties.integralBound 𝔩) : Y ∈ OptimalSubvarieties.integralBound 𝔨 := algebraMapIff_5.2 fun l => h (algebraMapIff_5.1 y l)
theorem toCMemIntegralBound_2 {𝔩 : Lie g} {A : matrixSymplecticGroup g ℚ} (h : A ∈ 𝔩) : OptimalSubvarieties.toC A ∈ OptimalSubvarieties.integralBound 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩
theorem vMembership_14 {W : Type} [AddCommGroup W] [Module ℂ W] {𝔩 : Lie g} (φ : matrixSymplecticGroup g ℂ →ₗ[ℂ] W) (V : Submodule ℂ W)
    (h : ∀ A ∈ 𝔩, φ (OptimalSubvarieties.toC A) ∈ V) {Y : matrixSymplecticGroup g ℂ} (y : Y ∈ OptimalSubvarieties.integralBound 𝔩) : φ Y ∈ V := vMembership_3 (U := 𝔩.toSubmodule) φ V h Y y
theorem submoduleIdentity_11 {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module ℚ A] [Module ℚ B] (φ : A →ₗ[ℚ] B) {s : Set A}
    {V : Submodule ℚ B} (h : ∀ x ∈ s, φ x ∈ V) {a : A} (ha : a ∈ Submodule.span ℚ s) : φ a ∈ V :=
  (Submodule.span_le (p := V.comap φ)).2 h ha
theorem toCIdentity_17 (A : matrixSymplecticGroup g₀ ℚ) : OptimalSubvarieties.toC (up f A) = up f (OptimalSubvarieties.toC A) := mapMatrixIdentity_4 (Rat.castHom ℂ) A
theorem castHomTransposeMapEq (l : ℂ →ₗ[ℚ] ℚ) (Y : matrixSymplecticGroup g₀ ℂ) : (up f Y).map l = up f (Y.map l) := by
  rw [up, ← oneApplyApplyIteEq (Rat.castHom ℂ), ← transpose_map]
  exact (ThetaGaloisOrbits.G.toCEqMul l _ _).trans (congrArg (· * _) (ThetaGaloisOrbits.G.toCEqMul_2 l _ _))
theorem lieIff_3 (hf : Function.Injective f) {𝔩 : Lie g₀} {A : matrixSymplecticGroup g ℚ} : A ∈ lieInProof_16 f 𝔩 ↔ ∃ A₀ ∈ 𝔩, A = up f A₀ :=
  ⟨fun h => (LieSubalgebra.lieSpan_le (K := lieInProof_8 (fun A => ∃ A₀ ∈ 𝔩, A = up f A₀) ⟨0, zero_mem _, onePointIdentity_2.symm⟩
    (by rintro _ _ ⟨a, x, rfl⟩ ⟨b, y, rfl⟩; exact ⟨_, add_mem x y, (updateIdentity_3 a b).symm⟩)
    (by rintro c _ ⟨a, x, rfl⟩; exact ⟨_, 𝔩.smul_mem c x, (algebraMapIdentity_30 c a).symm⟩)
    (by rintro _ _ ⟨a, x, rfl⟩ ⟨b, y, rfl⟩; exact ⟨_, wMembership x y, by rw [mulIdentity_140 hf, mulIdentity_140 hf, subIdentity_45]⟩))).2
    (by rintro _ ⟨a, x, rfl⟩; exact ⟨a, x, rfl⟩) h, fun ⟨a, x, e⟩ => LieSubalgebra.subset_lieSpan ⟨a, x, e.symm⟩⟩
theorem integralBoundIff_6 (hf : Function.Injective f) {𝔩 : Lie g₀} {Y : matrixSymplecticGroup g ℂ} :
    Y ∈ OptimalSubvarieties.integralBound (lieInProof_16 f 𝔩) ↔ ∃ Y₀ ∈ OptimalSubvarieties.integralBound 𝔩, Y = up f Y₀ := by
  refine ⟨fun h => ?_, fun ⟨a, x, e⟩ => algebraMapIff_5.2 fun l => (lieIff_3 hf).2 ⟨_, algebraMapIff_5.1 x l, by rw [e, castHomTransposeMapEq]⟩⟩
  obtain ⟨a, x, e⟩ := vMembership_14 .id ((OptimalSubvarieties.integralBound 𝔩).map (toFunMapAdd_16 ℂ f)) (fun A hA => by
    obtain ⟨a, x, rfl⟩ := (lieIff_3 hf).1 hA
    exact ⟨_, toCMemIntegralBound_2 x, (toCIdentity_17 a).symm⟩) h
  exact ⟨a, x, e.symm⟩
theorem lowOneApply : LieFinrankCondition := fun g₀ g r f hf => ⟨injectiveInProof_35 hf, fun R _ => ⟨mulEqOne_31 hf, mulIdentity_137 f, fun j => by
    ext a; simp [low, evalEqZero_2, ih, one_apply, Pi.single_apply]⟩, fun R _ => mulIdentity_155 f,
  fun _ => ⟨fun _ => lieIff_3 hf, fun _ => integralBoundIff_6 hf⟩⟩

variable {𝔞 𝔫 : Lie g} (h : ∀ a ∈ 𝔞, ∀ n ∈ 𝔫, a * n - n * a ∈ 𝔫)
include h
theorem addIff_3 {A : matrixSymplecticGroup g ℚ} : A ∈ 𝔞 ⊔ 𝔫 ↔ ∃ a ∈ 𝔞, A - a ∈ 𝔫 :=
  ⟨fun x => (sup_le (c := lieInProof_8 (fun A => ∃ a ∈ 𝔞, A - a ∈ 𝔫) ⟨0, zero_mem _, by simp⟩
    (fun _ _ ⟨a, x, y⟩ ⟨b, z, w⟩ => ⟨_, add_mem x z, by convert add_mem y w using 1; abel⟩)
    (fun c _ ⟨a, x, y⟩ => ⟨_, 𝔞.smul_mem c x, by rw [← smul_sub]; exact 𝔫.smul_mem c y⟩)
    fun _ _ ⟨a, x, y⟩ ⟨b, z, w⟩ => ⟨_, wMembership x z, by
      convert add_mem (sub_mem (h a x _ w) (h b z _ y)) (wMembership y w) using 1; noncomm_ring⟩)
    (fun a x => ⟨a, x, by simp⟩) fun n y => ⟨0, zero_mem _, by simpa using y⟩) x,
    fun ⟨a, x, y⟩ => by simpa using add_mem (le_sup_left (b := 𝔫) x) (le_sup_right (a := 𝔞) y)⟩
theorem integralBoundIdentity_2 {Y : matrixSymplecticGroup g ℂ} : Y ∈ OptimalSubvarieties.integralBound (𝔞 ⊔ 𝔫) ↔ ∃ a ∈ OptimalSubvarieties.integralBound 𝔞, Y - a ∈ OptimalSubvarieties.integralBound 𝔫 := by
  refine ⟨fun x => ?_, fun ⟨a, x, y⟩ => by simpa using add_mem (integralBoundBound_2 le_sup_left x) (integralBoundBound_2 le_sup_right y)⟩
  obtain ⟨a, x, n, y, e⟩ := Submodule.mem_sup.1 (vMembership_14 .id (OptimalSubvarieties.integralBound 𝔞 ⊔ OptimalSubvarieties.integralBound 𝔫) (fun A hA => by
    obtain ⟨a, x, y⟩ := (addIff_3 h).1 hA
    exact Submodule.mem_sup.2 ⟨_, toCMemIntegralBound_2 x, _, toCMemIntegralBound_2 y, (ThetaGaloisOrbits.G.matrixIdentity_179 _ _).symm.trans (by simp [OptimalSubvarieties.toC])⟩) x)
  exact ⟨a, x, by rw [← show a + n = Y from e]; simpa using y⟩
end

section
variable {R : Type} [CommRing R] {f : Fin g₀ → Fin g} (hf : Function.Injective f)
def matrixInProof_30 (f : Fin g₀ → Fin g) (A : matrixSymplecticGroup g₀ R) : matrixSymplecticGroup g R := up f A + (1 - up f 1)
theorem matrixEqOne_119 : matrixInProof_30 f (1 : matrixSymplecticGroup g₀ R) = 1 := by simp [matrixInProof_30]
theorem matrixIdentity_455 {S : Type} [CommRing S] (φ : R →+* S) (A : matrixSymplecticGroup g₀ R) : (matrixInProof_30 f A).map φ = matrixInProof_30 f (A.map φ) := by
  change φ.mapMatrix _ = _
  rw [matrixInProof_30, map_add, map_sub, map_one]
  exact congrArg₂ _ (mapMatrixIdentity_4 φ A) (congrArg _ ((mapMatrixIdentity_4 φ 1).trans (congrArg _ (map_one φ.mapMatrix))))
include hf
theorem matrixEqMul_79 (A B : matrixSymplecticGroup g₀ R) : matrixInProof_30 f A * up f B = up f (A * B) := by simp [matrixInProof_30, add_mul, sub_mul, mulIdentity_140 hf]
theorem matrixEqMul_74 (A B : matrixSymplecticGroup g₀ R) : up f A * matrixInProof_30 f B = up f (A * B) := by simp [matrixInProof_30, mul_add, mul_sub, mulIdentity_140 hf]
theorem matrixIdentity_1194 (A B : matrixSymplecticGroup g₀ R) : matrixInProof_30 f A * matrixInProof_30 f B = matrixInProof_30 f (A * B) := by
  rw [matrixInProof_30, add_mul, sub_mul, matrixEqMul_74 hf, matrixEqMul_74 hf]; simp [matrixInProof_30]
theorem matrixMemSymplecticGroup_4 {A : matrixSymplecticGroup g₀ R} (h : A ∈ symplecticGroup (Fin g₀) R) : matrixInProof_30 f A ∈ symplecticGroup (Fin g) R := by
  rw [SymplecticGroup.mem_iff'] at h ⊢
  have e : (matrixInProof_30 f A)ᵀ * J (Fin g) R = up f (Aᵀ * J (Fin g₀) R) + (J (Fin g) R - up f (J (Fin g₀) R)) := by
    simp [matrixInProof_30, mvPolynomialInProof_158, add_mul, sub_mul, mulIdentity_701 (mulIdentity_197 f)]
  rw [e, add_mul, sub_mul, matrixEqMul_74 hf, matrixEqMul_74 hf, h, matrixInProof_30, mul_add, mul_sub, tagEq (mulIdentity_137 f), tagEq (mulIdentity_137 f)]
  simp
theorem addIdentityUpdateIdentityEq : up (ih r f) (pp g₀ r R) = pp g r R := by
  have a : up (ih r f) (atTopElim g₀ r R + pp g₀ r R) = atTopElim g r R + pp g r R := by rw [addEqNatAdd, addEqNatAdd, addIdentity_22, natAddIdentity_5]
  rwa [updateIdentity_3, addIdentitySubalgebraEq hf, add_right_inj] at a
variable {n : matrixSymplecticGroup (g + r) R} {A : matrixSymplecticGroup (g₀ + r) R} {c : R} (k : ConeCondition 0 n)
include k
theorem mulIdentity_1548 (o : (evalEqZero_2 R (Fin.castAdd r ∘ f))ᵀ * n = 0) (hA : A * atTopElim g₀ r R = c • atTopElim g₀ r R) :
    up (ih r f) A * n = c • (atTopElim g r R * n) := by
  have e : up (ih r f) 1 * n = atTopElim g r R * n := by
    rw [subEqUniv, add_mul, add_mul, k.p, up, Matrix.mul_assoc, o]; simp
  rw [← mul_one A, ← mulIdentity_140 (injectiveInProof_35 hf), mul_assoc, e, ← mul_assoc, xIdentity_30 (subalgebraInProof_109 hf), hA, algebraMapIdentity_30, addIdentitySubalgebraEq hf, smul_mul_assoc]
theorem mulIdentity_1187 (o : n * evalEqZero_2 R (Fin.castAdd r ∘ f) = 0) (hA : pp g₀ r R * A = c • pp g₀ r R) :
    n * up (ih r f) A = c • (n * pp g r R) := by
  have e : n * up (ih r f) 1 = n * pp g r R := by
    rw [subEqUniv, mul_add, mul_add, k.2, up, ← Matrix.mul_assoc, ← Matrix.mul_assoc, o]; simp
  rw [← one_mul A, ← mulIdentity_140 (injectiveInProof_35 hf), ← mul_assoc, e, mul_assoc, mulIdentity_846 (subalgebraInProof_109 hf), hA, algebraMapIdentity_30, addIdentityUpdateIdentityEq hf, mul_smul_comm]
end

def ConeConditionCastAddCondition (f : Fin g₀ → Fin g) (𝔫 : Lie (g + r)) : Prop := ∀ n ∈ 𝔫, ConeCondition 0 n ∧ atTopElim g r ℚ * n + n * pp g r ℚ ∈ 𝔫 ∧
  (evalEqZero_2 ℚ (Fin.castAdd r ∘ f))ᵀ * n = 0 ∧ n * evalEqZero_2 ℚ (Fin.castAdd r ∘ f) = 0

section
variable {f : Fin g₀ → Fin g} (hf : Function.Injective f) {𝔫 hAckBound_7 : Lie (g + r)}
include hf
theorem isNilpotentInProof_7 (h : ConeConditionCastAddCondition f 𝔫) {𝔞 : Lie (g₀ + r)} (ha : ∀ A ∈ 𝔞, LowLieCondition A) :
    ∀ a ∈ lieInProof_16 (ih r f) 𝔞, ∀ n ∈ 𝔫, a * n - n * a ∈ 𝔫 := fun a x n y => by
  obtain ⟨A, hA, rfl⟩ := (lieIff_3 (injectiveInProof_35 hf)).1 x
  obtain ⟨c, k⟩ := ThetaGaloisOrbits.G.aevalIff_7.1 (ha A hA)
  obtain ⟨h1, h2, h3, h4⟩ := h n y
  rw [mulIdentity_1548 hf h1 h3 k.2, mulIdentity_1187 hf h1 h4 (k.p.trans (neg_smul _ _).symm), neg_smul, sub_neg_eq_add, ← smul_add]
  exact 𝔫.smul_mem c h2
theorem lieToSubmodule {𝔩 : Lie g₀} {N : ℕ} (h : SubmoduleSpanCondition 𝔩.toSubmodule N) : SubmoduleSpanCondition (lieInProof_16 f 𝔩).toSubmodule N := fun A hA => by
  obtain ⟨a, x, rfl⟩ := (lieIff_3 hf).1 hA
  change toFunMapAdd_16 ℚ f a ∈ _
  refine submoduleIdentity_11 _ ?_ (h x)
  rintro _ ⟨y, B, b, rfl⟩
  exact Submodule.subset_span ⟨(lieIff_3 hf).2 ⟨_, y, rfl⟩, up f B, boundedDegree_13 hf b, mapMatrixIdentity_4 (Int.castRingHom ℚ) B⟩
theorem finiteDimensionalAdjoin (h : ConeConditionCastAddCondition f 𝔫) {𝔞 : Lie (g₀ + r)} (ha : ∀ A ∈ 𝔞, LowLieCondition A) {N : ℕ} (s : TotalDegreeCondition 𝔞 N) (s' : SubmoduleSpanCondition 𝔫.toSubmodule N) :
    ∃ 𝔮 : Lie (g + r), (∀ A ∈ 𝔮, LowLieCondition A) ∧ TotalDegreeCondition 𝔮 N ∧ ∀ Y, Y ∈ OptimalSubvarieties.integralBound 𝔮 ↔ ∃ A ∈ OptimalSubvarieties.integralBound 𝔞, Y - up (ih r f) A ∈ OptimalSubvarieties.integralBound 𝔫 := by
  have b := isNilpotentInProof_7 hf h ha
  have hi := injectiveInProof_35 (r := r) hf
  refine ⟨lieInProof_16 (ih r f) 𝔞 ⊔ 𝔫, fun A hA => ?_, ?_, fun Y => (integralBoundIdentity_2 b).trans ⟨fun ⟨a, x, y⟩ => ?_,
    fun ⟨a, x, y⟩ => ⟨_, (integralBoundIff_6 hi).2 ⟨a, x, rfl⟩, y⟩⟩⟩
  · obtain ⟨_, x', y⟩ := (addIff_3 b).1 hA
    obtain ⟨a, x, rfl⟩ := (lieIff_3 hi).1 x'
    obtain ⟨c, k⟩ := ThetaGaloisOrbits.G.aevalIff_7.1 (ha a x)
    exact ThetaGaloisOrbits.G.aevalIff_7.2 ⟨_, by simpa using (coneCondition_7 hf k).add (h _ y).1⟩
  · obtain ⟨δ, hδ, s⟩ := s
    have inv : (⟨matrixInProof_30 (ih r f) δ.1, matrixMemSymplecticGroup_4 hi δ.2⟩ : submoduleAddSubmonoid (g + r))⁻¹ = ⟨matrixInProof_30 (ih r f) δ⁻¹.1, matrixMemSymplecticGroup_4 hi δ⁻¹.2⟩ :=
      inv_eq_of_mul_eq_one_right (Subtype.ext ((matrixIdentity_1194 hi _ _).trans
        ((congrArg _ (congrArg Subtype.val (mul_inv_cancel δ))).trans matrixEqOne_119)))
    have logBound_4 : ∀ A : matrixSymplecticGroup (g₀ + r) ℤ, derivationInProof (matrixInProof_30 (ih r f) A) = matrixInProof_30 (ih r f) (derivationInProof A) := matrixIdentity_455 (Int.castRingHom ℚ)
    refine ⟨⟨matrixInProof_30 (ih r f) δ.1, matrixMemSymplecticGroup_4 hi δ.2⟩, ThetaGaloisOrbits.G.baseVarIffMul.2 ?_, fun A hA => ?_⟩
    · rw [← addIdentitySubalgebraEq hf]; exact (matrixEqMul_79 hi _ _).trans (congrArg _ (ThetaGaloisOrbits.G.baseVarIffMul.1 hδ))
    simp only [inv, logBound_4]
    obtain ⟨_, x', y⟩ := (addIff_3 b).1 hA
    obtain ⟨a, x, rfl⟩ := (lieIff_3 hi).1 x'
    rw [← add_sub_cancel (toFunMapAdd_16 ℚ (ih r f) a) A]
    refine add_mem (submoduleIdentity_11 _ ?_ (s x)) (Submodule.span_mono ?_ (s' y))
    · rintro a ⟨x, B, b, e⟩
      refine Submodule.subset_span ⟨le_sup_left (b := 𝔫) ((lieIff_3 hi).2 ⟨_, x, rfl⟩), up _ B, boundedDegree_13 hi b, ?_⟩
      exact (mapMatrixIdentity_4 (Int.castRingHom ℚ) B).trans ((congrArg _ e).trans (by rw [← matrixEqMul_74 hi, ← matrixEqMul_79 hi]; rfl))
    · rintro n ⟨y, B, b, e⟩
      obtain ⟨h1, -, h3, h4⟩ := h n y
      refine ⟨le_sup_right (a := lieInProof_16 (ih r f) 𝔞) y, B, b, e.trans ?_⟩
      have l : matrixInProof_30 (ih r f) (derivationInProof δ.1) * n = n := by
        rw [matrixInProof_30, add_mul, sub_mul, mulIdentity_1548 (A := derivationInProof δ.1) hf h1 h3 ((ThetaGaloisOrbits.G.castMatrixIdentity_4 hδ).trans (one_smul _ _).symm),
          mulIdentity_1548 hf h1 h3 ((one_mul _).trans (one_smul _ _).symm)]
        simp
      rw [l, matrixInProof_30, mul_add, mul_sub, mulIdentity_1187 (A := derivationInProof δ⁻¹.1) hf h1 h4 ((ThetaGaloisOrbits.G.castMatrixIdentity_6 (ThetaGaloisOrbits.G.baseVarInProof_3 hδ)).trans (one_smul _ _).symm),
        mulIdentity_1187 hf h1 h4 ((mul_one _).trans (one_smul _ _).symm)]
      simp
  · obtain ⟨a', x', rfl⟩ := (integralBoundIff_6 hi).1 x
    exact ⟨a', x', y⟩
end

def pairEqInt (f : Fin g₀ → Fin g) : Fin (g₀ + g₀) → Fin (g + g) :=
  Fin.addCases (fun i => Fin.castAdd g (f i)) fun i => Fin.natAdd g (f i)
theorem injectiveInProof_205 {f : Fin g₀ → Fin g} (hf : Function.Injective f) : Function.Injective (pairEqInt f) := fun a b e => by
  induction a using Fin.addCases <;> induction b using Fin.addCases <;> simp [pairEqInt, Fin.ext_iff, -Fin.natAdd_eq_addNat] at e ⊢
  · exact congrArg _ (hf (Fin.ext e))
  · rename_i i j; have := (f i).2; omega
  · rename_i i j; have := (f j).2; omega
  · exact congrArg _ (hf (Fin.ext e))
theorem addCasesNatAddEqAddNat (f : Fin g₀ → Fin g) (b : Bool) :
    ih (r + r) (pairEqInt f) ∘ ThetaGaloisOrbits.ixImpl (g := g₀) (r := r) b = ThetaGaloisOrbits.ixImpl b ∘ ih r f := funext fun i => by
  cases b <;> induction i using Fin.addCases <;> simp [ih, pairEqInt, ThetaGaloisOrbits.ixImpl, elimBoxEq, -Fin.natAdd_eq_addNat]
theorem addIdentity_1012 {R : Type} [CommRing R] (f : Fin g₀ → Fin g) (A B : matrixSymplecticGroup (g₀ + r) R) :
    up (ih (r + r) (pairEqInt f)) (rootMultiplicityEqD A B) = rootMultiplicityEqD (up (ih r f) A) (up (ih r f) B) := by
  simp only [fromBlocksIdentity_8, updateIdentity_3, addIdentity_22, addCasesNatAddEqAddNat]
theorem aIdentity_194 {R : Type} [CommRing R] {A B A' B' : matrixSymplecticGroup (g + r) R} (e : rootMultiplicityEqD A B = rootMultiplicityEqD A' B') : A = A' ∧ B = B' := by
  have := fromBlocks_inj.1 ((reindex _ _).injective e)
  exact ⟨this.1, this.2.2.2⟩
theorem mulEqZero_68 {G : ℕ} {F : Fin (g₀ + g₁) → Fin G} {X : matrixSymplecticGroup G ℚ} (a : X * evalEqZero_2 ℚ (F ∘ Fin.castAdd g₁) = 0)
    (b : X * evalEqZero_2 ℚ (F ∘ Fin.natAdd g₀) = 0) : X * evalEqZero_2 ℚ F = 0 := by
  rw [← mulIdentity_839, ← Matrix.mul_assoc] at a b
  rw [← Matrix.mul_one (X * _), ← castAddEqOne g₀ g₁]
  simp [up, Matrix.mul_add, ← Matrix.mul_assoc, a, b]
theorem lieLieIff {f : Fin g₀ → Fin g} {𝔫 : Lie (g + r)} (h : ConeConditionCastAddCondition f 𝔫) (b : Bool) :
    ConeConditionCastAddCondition (r := r + r) (pairEqInt f) (lieInProof_16 (ThetaGaloisOrbits.ixImpl b) 𝔫) := fun a x => by
  obtain ⟨n, y, rfl⟩ := (lieIff_3 (injectiveInProof_18 b)).1 x
  obtain ⟨h1, h2, h3, h4⟩ := h n y
  have key : ∀ n : matrixSymplecticGroup (g + r) ℚ, n * evalEqZero_2 ℚ (Fin.castAdd r ∘ f) = 0 →
      up (ThetaGaloisOrbits.ixImpl b) n * evalEqZero_2 ℚ (Fin.castAdd (r + r) ∘ pairEqInt f) = 0 := fun n e => by
    have e1 : (Fin.castAdd (r + r) ∘ pairEqInt f) ∘ Fin.castAdd g₀ = ThetaGaloisOrbits.ixImpl false ∘ Fin.castAdd r ∘ f :=
      funext fun i => by simp [pairEqInt, ThetaGaloisOrbits.ixImpl, elimBoxEq, -Fin.natAdd_eq_addNat]
    have e2 : (Fin.castAdd (r + r) ∘ pairEqInt f) ∘ Fin.natAdd g₀ = ThetaGaloisOrbits.ixImpl true ∘ Fin.castAdd r ∘ f :=
      funext fun i => by simp [pairEqInt, ThetaGaloisOrbits.ixImpl, elimBoxEq, -Fin.natAdd_eq_addNat]
    have z : ∀ b', up (ThetaGaloisOrbits.ixImpl b) n * evalEqZero_2 ℚ (ThetaGaloisOrbits.ixImpl b' ∘ Fin.castAdd r ∘ f) = 0 := fun b' => by
      rw [← mulIdentity_839, up, Matrix.mul_assoc, ← Matrix.mul_assoc (evalEqZero_2 ℚ _)ᵀ]
      cases b <;> cases b' <;>
        simp [mulEqOne_31 (injectiveInProof_18 _), mulEqZero_5 elimCardNe, mulEqZero_5 fun x y => (elimCardNe y x).symm, Matrix.mul_assoc, e]
    exact mulEqZero_68 (e1 ▸ z false) (e2 ▸ z true)
  refine ⟨⟨impMatrix h1.1, by rw [xIdentity_30 (subalgebraInProof_84 b), h1.2, zero_smul, zero_smul, onePointIdentity_2]⟩, (lieIff_3 (injectiveInProof_18 b)).2 ⟨_, h2, by
    rw [mulIdentity_506 (subalgebraInProof_84 b), mulIdentity_436 (subalgebraInProof_84 b), updateIdentity_3]⟩, ?_, key n h4⟩
  simpa [mvPolynomialInProof_158] using congrArg transpose (key nᵀ (by simpa using congrArg transpose h3))

theorem integralBoundIff_3 {f : Fin g₀ → Fin g} (hf : Function.Injective f) {𝔫 hAckBound_7 : Lie (g + r)} (h : ConeConditionCastAddCondition f 𝔫) (h' : ConeConditionCastAddCondition f hAckBound_7)
    {𝔞 : Lie ((g₀ + g₀) + (r + r))} (ha : ∀ A ∈ 𝔞, LowLieCondition A) {N : ℕ} (s : TotalDegreeCondition 𝔞 N) (t : SubmoduleSpanCondition 𝔫.toSubmodule N)
    (t' : SubmoduleSpanCondition hAckBound_7.toSubmodule N) : ∃ 𝔮 : Lie ((g + g) + (r + r)), (∀ A ∈ 𝔮, LowLieCondition A) ∧ TotalDegreeCondition 𝔮 N ∧
      ∀ Y' Y : matrixSymplecticGroup (g + r) ℂ, rootMultiplicityEqD Y' Y ∈ OptimalSubvarieties.integralBound 𝔮 ↔ ∃ A' A : matrixSymplecticGroup (g₀ + r) ℂ, rootMultiplicityEqD A' A ∈ OptimalSubvarieties.integralBound 𝔞 ∧
        Y' - up (ih r f) A' ∈ OptimalSubvarieties.integralBound hAckBound_7 ∧ Y - up (ih r f) A ∈ OptimalSubvarieties.integralBound 𝔫 := by
  have b : ∀ a ∈ lieInProof_16 (ThetaGaloisOrbits.ixImpl false) hAckBound_7, ∀ n ∈ lieInProof_16 (ThetaGaloisOrbits.ixImpl true) 𝔫, a * n - n * a ∈ lieInProof_16 (ThetaGaloisOrbits.ixImpl true) 𝔫 := fun a x n y => by
    obtain ⟨a, -, rfl⟩ := (lieIff_3 (injectiveInProof_18 _)).1 x
    obtain ⟨n, -, rfl⟩ := (lieIff_3 (injectiveInProof_18 _)).1 y
    rw [mulEqZero_24 elimCardNe, mulEqZero_24 fun x y => (elimCardNe y x).symm, sub_self]
    exact zero_mem _
  obtain ⟨𝔮, p, z, e⟩ := finiteDimensionalAdjoin (r := r + r) (𝔫 := lieInProof_16 (ThetaGaloisOrbits.ixImpl false) hAckBound_7 ⊔ lieInProof_16 (ThetaGaloisOrbits.ixImpl true) 𝔫) (injectiveInProof_205 hf) (fun n y => by
    obtain ⟨a, x, y⟩ := (addIff_3 b).1 y
    obtain ⟨a1, a2, a3, a4Impl⟩ := lieLieIff h' false a x
    obtain ⟨b1Impl, b2Impl, b3Impl, b4Impl⟩ := lieLieIff h true _ y
    rw [← add_sub_cancel a n]
    exact ⟨by simpa using a1.add b1Impl, (addIff_3 b).2 ⟨_, a2, by convert b2Impl using 1; noncomm_ring⟩,
      by rw [Matrix.mul_add, a3, b3Impl, add_zero], by rw [Matrix.add_mul, a4Impl, b4Impl, add_zero]⟩) ha s (fun n y => by
    obtain ⟨a, x, y⟩ := (addIff_3 b).1 y
    rw [← add_sub_cancel a n]
    refine add_mem (Submodule.span_mono ?_ (lieToSubmodule (injectiveInProof_18 _) t' x)) (Submodule.span_mono ?_ (lieToSubmodule (injectiveInProof_18 _) t y))
    · exact fun _ w => ⟨le_sup_left (b := lieInProof_16 (ThetaGaloisOrbits.ixImpl true) 𝔫) w.1, w.2⟩
    · exact fun _ w => ⟨le_sup_right (a := lieInProof_16 (ThetaGaloisOrbits.ixImpl false) hAckBound_7) w.1, w.2⟩)
  refine ⟨𝔮, p, z, fun Y' Y => (e _).trans ⟨fun ⟨A, x, y⟩ => ?_, fun ⟨A', A, x, y', y⟩ => ⟨_, x, (integralBoundIdentity_2 b).2
    ⟨_, (integralBoundIff_6 (injectiveInProof_18 _)).2 ⟨_, y', rfl⟩, (integralBoundIff_6 (injectiveInProof_18 _)).2 ⟨_, y, by
      simp only [addIdentity_1012]; simp only [fromBlocksIdentity_8, subIdentity_45]; abel⟩⟩⟩⟩⟩
  obtain ⟨a, y1Impl, y2⟩ := (integralBoundIdentity_2 b).1 y
  obtain ⟨n', y', rfl⟩ := (integralBoundIff_6 (injectiveInProof_18 _)).1 y1Impl
  obtain ⟨n, y, w⟩ := (integralBoundIff_6 (injectiveInProof_18 _)).1 y2
  have hi := injectiveInProof_35 (r := r + r) (injectiveInProof_205 hf)
  have w1Impl : up (ih (r + r) (pairEqInt f)) A = rootMultiplicityEqD (Y' - n') (Y - n) := by
    simp only [fromBlocksIdentity_8, subIdentity_45] at w ⊢; rw [← w]; abel
  have o : up (ih (r + r) (pairEqInt f)) (1 : matrixSymplecticGroup _ ℂ) = rootMultiplicityEqD (up (ih r f) 1) (up (ih r f) 1) := by
    rw [← addIdentity_1012, rootMultiplicityEqD, fromBlocks_one]; exact congrArg _ (submatrix_one_equiv _).symm
  have w2Impl : up (ih (r + r) (pairEqInt f)) A = rootMultiplicityEqD (up (ih r f) ((evalEqZero_2 ℂ (ih r f))ᵀ * (Y' - n') * evalEqZero_2 ℂ (ih r f)))
      (up (ih r f) ((evalEqZero_2 ℂ (ih r f))ᵀ * (Y - n) * evalEqZero_2 ℂ (ih r f))) := by
    rw [← one_mul A, ← mul_one (1 * A), ← mulIdentity_140 hi, ← mulIdentity_140 hi, w1Impl, o]
    simp only [fromBlocksIdentity_8, add_mul, mul_add, mulIdentity_140 (injectiveInProof_18 _), mulEqZero_24 elimCardNe, mulEqZero_24 fun x y => (elimCardNe y x).symm,
      add_zero, zero_add]
    simp only [up, Matrix.mul_one, Matrix.mul_assoc]
  obtain ⟨u', u⟩ := aIdentity_194 (w1Impl.symm.trans w2Impl)
  rw [← addIdentity_1012] at w2Impl
  exact ⟨_, _, injectiveInProof_26 hi w2Impl ▸ x, by rw [← u']; simpa using y', by rw [← u]; simpa using y⟩
end OptimalSubvarieties.EffectiveLieBounds
