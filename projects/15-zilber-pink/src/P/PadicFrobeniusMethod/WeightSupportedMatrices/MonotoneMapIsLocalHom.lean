import P.PadicFrobeniusMethod.WeightSupportedMatrices.StdNegDotProduct
import P.PadicFrobeniusMethod.WeightSupportedMatrices.LeadSignEqNegOneOfNeg
import P.PadicFrobeniusMethod.WeightSupportedMatrices.StatementEqProofType
set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups
open Matrix PureShimura.L
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {R : Type} [CommRing R]
open Decompositions (ProjectiveVarietiesCondition diagonalFMembershipDiagonal StdIsUnitSepKaData subringPadicAlgCl)
variable {i j : Fin n} {m : ℤ} {ν μ ρ : Fin l → ℤ} {Λ Λ' : LtImpl l} {Ψ : Set (Fin l → ℤ)} {g g' u : FlipCondition n R}

def padicIntIffValuation (w : diagonalFMembershipDiagonal l) : subalgebraEnd_2 l := w.toAddMonoidHom.toIntLinearMap
variable (H R Λ) in
def submonoidInProof_7 : Submonoid (FlipCondition n R) where
  carrier := {g | g ∈ G H Λ ⊤ ∧ ∃ w, ProjectiveVarietiesCondition H w g ∧ padicIntIffValuation w ∈ tailIdentity_2 H Λ}
  one_mem' := ⟨one_mem _, _, Decompositions.reflInProof (one_mem (T H ⊤)), one_mem (tailIdentity_2 H Λ)⟩
  mul_mem' := fun ⟨a, _, b, c⟩ ⟨d, _, e, f⟩ => ⟨mul_mem a d, _, b.mul e, mul_mem c f⟩
theorem topLeSubmonoid : T H ⊤ ≤ submonoidInProof_7 H R Λ := fun _ h => ⟨gMembership h, _, Decompositions.reflInProof h, one_mem (tailIdentity_2 H Λ)⟩
theorem mulMemTop_5 (c : EvalDistinctExpSymCondition H i j m ν) (h : H.wt i ∈ Λ) (a b : R) : x H i a * x H j b * x H i a ∈ G H Λ ⊤ :=
  mul_mem (mul_mem (leSupRightMvPolynomialMem c.differentiableAtGtIntegral h trivial) (leSupRightMvPolynomialMem c.valueNeZero_32 (c.existsCharZeroIsAlgClosed ▸ neg_mem h) trivial)) (leSupRightMvPolynomialMem c.differentiableAtGtIntegral h trivial)
theorem StdIsUnitSepData.existsSubring (γ : StdIsUnitSepData H R) {ω} (h : ω ∈ tailIdentity_2 H Λ) : ∃ s ∈ G H Λ (⊤ : Subring R), ∃ w, ProjectiveVarietiesCondition H w s ∧ padicIntIffValuation w = ω := by
  induction h using Submonoid.closure_induction with
  | one => exact ⟨1, one_mem _, _, Decompositions.reflInProof (one_mem (T H ⊤)), rfl⟩
  | mul a b _ _ ha hb =>
    obtain ⟨s, s1, w, s2, rfl⟩ := ha
    obtain ⟨t, t1, v, t2, rfl⟩ := hb
    exact ⟨_, mul_mem s1 t1, _, s2.mul t2, rfl⟩
  | mem a h =>
    obtain ⟨i, j, m, ν, c, h, rfl⟩ := h
    obtain ⟨p, hp, up⟩ := γ.relIndexIdentity (γ.arithmeticActionIdentity_3 c)
    obtain ⟨q, hq⟩ := up.exists_right_inv
    exact ⟨_, mulMemTop_5 c h q (-1), _, Decompositions.twoInProof_4 γ.toTwoFamGenSymData c hp (by rw [hq, one_mul]), rfl⟩
theorem StdIsUnitSepData.submonoidEqMul {k : Type} [Field k] {g : FlipCondition n k} (γ : StdIsUnitSepData H k) (hμ : subringPadicAlgCl H Λ μ) (hν : subringPadicAlgCl H Λ ν) (hg : g ∈ G H Λ ⊤) :
    ∃ u ∈ mvPolynomialInProof_6 H Λ ⊤ μ, ∃ s ∈ submonoidInProof_7 H k Λ, ∃ u' ∈ mvPolynomialInProof_6 H Λ ⊤ ν, g = u * s * u' := by
  have := Decompositions.valuationIdentity_6 γ.toTwoFamGenSymData γ.hasFDerivAtIdentity (Z := {z | ∃ s ∈ submonoidInProof_7 H k Λ, ∃ u' ∈ mvPolynomialInProof_6 H Λ ⊤ ν, z = s * u'}) ?_ hμ
    ⟨1, one_mem _, 1, one_mem _, (one_mul _).symm⟩
    (by rintro t _ ⟨s, a, u, b, rfl⟩; exact ⟨_, mul_mem (topLeSubmonoid (Decompositions.logBoundMemSubring t)) a, u, b, (mul_assoc _ _ _).symm⟩) hg
  · obtain ⟨u, a, _, ⟨s, b, u', c, rfl⟩, e⟩ := this
    exact ⟨u, a, s, b, u', c, e.trans (mul_assoc _ _ _).symm⟩
  rintro i j hi k1Impl e a _ ⟨s, s0, u, hu, rfl⟩
  obtain ⟨s1, w, s2, -⟩ := id s0
  obtain ⟨i', c, e1, p1, p2, p3Impl⟩ := s2.pass γ.toTwoFamGenSymData s1 hi k1Impl
  obtain ⟨j', d, e2, q1Impl, q2Impl, q3Impl⟩ := s2.pass γ.toTwoFamGenSymData s1 (Decompositions.valueNeZero_30 e hi) (Decompositions.topMemRangeBound_2 e k1Impl)
  have e' : H.wt i' + H.wt j' = 0 := by rw [e1, e2, ← map_add, e, map_zero]
  by_cases f : 0 < H.wt i' ⬝ᵥ ν
  · exact ⟨0, _, ⟨s, s0, _, mul_mem (Decompositions.mvPolynomialMembership_7 p2 f (a := c * a) trivial) hu, rfl⟩, by rw [oneIdentity_9, one_mul, ← mul_assoc, p3Impl, mul_assoc]⟩
  by_cases a0 : a = 0
  · exact ⟨0, _, ⟨s, s0, u, hu, rfl⟩, by rw [a0, oneIdentity_9, oneIdentity_9]⟩
  obtain ⟨m, η, o⟩ := γ.hasFDerivAtIdentity.arithmeticActionIdentity_3 (Decompositions.valueNeZero_30 e hi) ((add_comm _ _).trans e)
  obtain ⟨p, hp, up⟩ := γ.relIndexIdentity (γ.arithmeticActionIdentity_3 o)
  refine ⟨(p * a)⁻¹, _, ⟨_, mul_mem (⟨mulMemTop_5 o (Decompositions.topMemRangeBound_2 e k1Impl) (-(p * a)⁻¹) a, _, Decompositions.twoInProof_4 γ.toTwoFamGenSymData o hp
    (by have := up.ne_zero; field_simp), tailIdentityMembership o (Decompositions.topMemRangeBound_2 e k1Impl)⟩ : _ ∈ submonoidInProof_7 H k Λ) s0, _, mul_mem (Decompositions.mvPolynomialMembership_7 q2Impl
      (by have := hν i' p1 p2; rw [Decompositions.eqNegOfAddEqZeroRightNegDotProductEq e']; omega) (a := d * (p * a)⁻¹) trivial) hu, rfl⟩, ?_⟩
  rw [mul_assoc _ s, ← mul_assoc s (x H j' _), ← q3Impl]
  simp only [← mul_assoc, γ.addIdentity_59 o.differentiableAtGtIntegral, add_neg_cancel, oneIdentity_9, one_mul]
  rw [mul_assoc (x H i a) (x H j _), γ.addIdentity_59 o.differentiableAtGtIntegral, neg_add_cancel, oneIdentity_9, mul_one]

section
variable {R' : Type} [CommRing R'] (φ : R →+* R') (h2 : IsUnit (2 : R))
include h2
theorem mapMatrixMemTop (h : g ∈ G H Λ ⊤) : φ.mapMatrix g ∈ G H Λ ⊤ :=
  (sup_le (maxBound fun ν u _ _ => Submonoid.mem_comap.2 (mapMatrixEqUnits φ ν u ▸ gMembership (submonoidSubsetClosureMem ν trivial trivial)))
    (monotoneLe fun i a b c _ => Submonoid.mem_comap.2 (mapMatrixIdentity_3 φ h2 i c ▸ leSupRightMvPolynomialMem a b trivial)) : _ ≤ (G H Λ ⊤).comap φ.mapMatrix) h
variable (s : Function.Surjective φ)
include s
theorem topLeMapMatrix_2 : U H ⊤ Ψ ≤ (U H ⊤ Ψ).map φ.mapMatrix := monotoneLe fun i a b c _ => by
  obtain ⟨c, rfl⟩ := s c; exact ⟨_, submonoidSubsetClosureMem_2 a b trivial, mapMatrixIdentity_3 φ h2 i c⟩
omit h2 in
theorem topLeMapMatrix [IsLocalHom φ] : T H ⊤ ≤ (T H ⊤).map φ.mapMatrix := maxBound fun ν u _ _ => by
  obtain ⟨a, ha⟩ := s u
  obtain ⟨v, rfl⟩ := isUnit_of_map_unit φ a (ha ▸ u.isUnit)
  exact ⟨_, submonoidSubsetClosureMem ν (u := v) trivial trivial, (mapMatrixEqUnits φ ν v).trans (congrArg _ (Units.ext ha))⟩
theorem gEqSubtype [IsLocalHom φ] : G H Λ ⊤ ≤ (G H Λ ⊤).map φ.mapMatrix :=
  sup_le ((topLeMapMatrix φ s).trans (Submonoid.monotone_map gMembership)) ((topLeMapMatrix_2 φ h2 s).trans (Submonoid.monotone_map leSupRightGMembershipLe))
end
theorem Std.refine (σ : Std H) (ν) : ∃ ρ, (∀ a, H.wt a ≠ 0 → H.wt a ⬝ᵥ ρ ≠ 0) ∧ (∀ a, 0 < H.wt a ⬝ᵥ ρ → 0 ≤ H.wt a ⬝ᵥ ν) ∧
    ∀ a, 0 < H.wt a ⬝ᵥ -ρ → 0 ≤ H.wt a ⬝ᵥ -ν := by
  obtain ⟨M, hM⟩ := Finite.exists_le fun a => |H.wt a ⬝ᵥ 1|
  have k : ∀ a, (H.wt a ⬝ᵥ ν < 0 → H.wt a ⬝ᵥ ((M + 1) • ν + 1) < 0) ∧ (0 < H.wt a ⬝ᵥ ν → 0 < H.wt a ⬝ᵥ ((M + 1) • ν + 1)) := fun a => by
    have := abs_le.1 (hM a)
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    exact ⟨fun _ => by nlinarith, fun _ => by nlinarith⟩
  refine ⟨(M + 1) • ν + 1, fun a b c => ?_, fun a b => by have := k a; omega, fun a => by
    have := k a; rw [dotProduct_neg, dotProduct_neg]; omega⟩
  have z : H.wt a ⬝ᵥ ν = 0 := by have := k a; omega
  rw [dotProduct_add, dotProduct_smul, z, smul_zero, zero_add] at c
  exact Decompositions.baseElim (Λ := ⊤) σ a b trivial c
section
variable (γ : TwoFamGenSymData H R) (z : ∀ v ∈ Λ', v ∈ Λ ∧ v ⬝ᵥ μ = 0)
include γ z
theorem TwoFamGenSymData.idealEqLog (h : g ∈ G H Λ' ⊤) (h' : g' ∈ G H Λ' ⊤) (e : g * g' = 1) (hu : u ∈ mvPolynomialInProof_6 H Λ ⊤ μ) : g * u * g' ∈ mvPolynomialInProof_6 H Λ ⊤ μ := by
  have k : ∀ v ∈ Λ', ∀ w ∈ mvPolynomialInProof_3 Λ μ 0, v + w ∈ mvPolynomialInProof_3 Λ μ 0 := fun v a w b =>
    ⟨add_mem (z v a).1 b.1, by rw [add_dotProduct, (z v a).2, zero_add]; exact b.2⟩
  refine γ.lamIff.2 ⟨((γ.submoduleBound_2 h).1.mul (γ.lamIff.1 hu).1).mul (γ.submoduleBound_2 h').1, ?_⟩
  rw [← e, ← sub_mul, ← mul_sub_one]
  exact mulMemSubmodule (mulMemSubmodule (γ.submoduleBound_2 h).2 (γ.lamIff.1 hu).2 k) (γ.submoduleBound_2 h').2 fun v a w b => add_comm w v ▸ k w b v a
def TwoFamGenSymData.submonoidInProof_3 : Submonoid (FlipCondition n R) where
  carrier := {g | ∃ u ∈ mvPolynomialInProof_6 H Λ ⊤ μ, ∃ m ∈ G H Λ' ⊤, g = u * m}
  one_mem' := ⟨1, one_mem _, 1, one_mem _, (one_mul _).symm⟩
  mul_mem' := by
    rintro _ _ ⟨u, a, m, b, rfl⟩ ⟨v, c, t, d, rfl⟩
    obtain ⟨m', m1, prodEqMul, maxLeMaxRightMap⟩ := γ.mulEqOne b
    exact ⟨_, mul_mem a (γ.idealEqLog z b m1 prodEqMul c), _, mul_mem b d, by simp only [mul_assoc, ← mul_assoc m', maxLeMaxRightMap, one_mul]⟩
theorem TwoFamGenSymData.mvPolynomialEqMul_6 (h : g ∈ γ.submonoidInProof_3 z) : ∃ m ∈ G H Λ' ⊤, ∃ u ∈ mvPolynomialInProof_6 H Λ ⊤ μ, g = m * u := by
  obtain ⟨u, a, m, b, rfl⟩ := h
  obtain ⟨m', m1, prodEqMul, maxLeMaxRightMap⟩ := γ.mulEqOne b
  exact ⟨m, b, _, γ.idealEqLog z m1 b maxLeMaxRightMap a, by rw [← mul_assoc, ← mul_assoc, prodEqMul, one_mul]⟩
theorem TwoFamGenSymData.gMemSubmonoid (h : g ∈ G H Λ' ⊤) : g ∈ γ.submonoidInProof_3 z := ⟨1, one_mem _, g, h, (one_mul _).symm⟩
theorem TwoFamGenSymData.mvPolynomialLeSubmonoid (z' : ∀ v ∈ Λ, v ⬝ᵥ μ = 0 → v ∈ Λ') (r : ∀ a, 0 < H.wt a ⬝ᵥ ρ → 0 ≤ H.wt a ⬝ᵥ μ) : mvPolynomialInProof_6 H Λ ⊤ ρ ≤ γ.submonoidInProof_3 z :=
  monotoneLe fun i a b _ _ => (r i b.2).eq_or_lt.elim (fun e => γ.gMemSubmonoid z (leSupRightMvPolynomialMem a (z' _ b.1 e.symm) trivial))
    fun e => ⟨_, Decompositions.mvPolynomialMembership_7 b.1 e trivial, 1, one_mem _, (mul_one _).symm⟩
end

variable (γ : StdIsUnitSepData H R) (δ : StdIsUnitSepKaData H R)
include γ δ
theorem StdIsUnitSepData.oneLeValuation {R' : Type} [CommRing R'] (φ : R →+* R') [IsLocalHom φ] (r : ∀ a, H.wt a ≠ 0 → H.wt a ⬝ᵥ ρ ≠ 0)
    (hm : MvPolynomialIsHomogeneousCondition H.L g) (e : g * g' = 1) (hs : g ∈ submoduleInProof_7 H R Λ) (hs' : g' ∈ submoduleInProof_7 H R Λ) (h1 : φ.mapMatrix g = 1) :
    ∃ u ∈ mvPolynomialInProof_6 H Λ ⊤ (-ρ), ∃ t ∈ T H ⊤, ∃ u' ∈ mvPolynomialInProof_6 H Λ ⊤ ρ, g = u * t * u' :=
  let ⟨u, a, u', b, m, c, d, f⟩ := γ.idealIdentity_2 φ r hm e hs hs' h1
  ⟨u, a, m, δ.tor c.2 c.1.exists_right_inv.choose_spec f fun _ => trivial, u', b, d⟩
theorem StdIsUnitSepData.lift {R' : Type} [CommRing R'] (φ : R →+* R') [IsLocalHom φ] (s : Function.Surjective φ)
    (hm : MvPolynomialIsHomogeneousCondition H.L g) (e : g * g' = 1) (hs : g ∈ submoduleInProof_7 H R Λ) (hs' : g' ∈ submoduleInProof_7 H R Λ) (h1 : φ.mapMatrix g ∈ G H Λ ⊤) : g ∈ G H Λ ⊤ := by
  obtain ⟨k, k1Impl, k2Impl⟩ := gEqSubtype φ γ.two s h1
  obtain ⟨k', k3, k4, k5⟩ := γ.mulEqOne k1Impl
  obtain ⟨u, a, t, b, u', c, d⟩ := γ.oneLeValuation δ φ (fun a b => Decompositions.baseElim (Λ := ⊤) γ.hasFDerivAtIdentity a b trivial) (hm.mul (γ.submoduleBound_2 k3).1) (Decompositions.mulEqOne_6 e k5)
    (mulMemSubmodule hs (γ.submoduleBound_2 k3).2 (Decompositions.addMemMvPolynomialMem Λ)) (mulMemSubmodule (γ.submoduleBound_2 k1Impl).2 hs' (Decompositions.addMemMvPolynomialMem Λ)) (by rw [map_mul, ← k2Impl, ← map_mul, k4, map_one])
  rw [← mul_one g, ← k5, ← mul_assoc, d]
  exact mul_mem (mul_mem (mul_mem (gMembership_2 a) (gMembership b)) (gMembership_2 c)) k1Impl
theorem StdIsUnitSepData.nonnegativeLeMul {w} (hg : g ∈ G H Λ ⊤) (h : ProjectiveVarietiesCondition H w g) (hw : padicIntIffValuation w ∈ tailIdentity_2 H Λ') : g ∈ G H Λ' ⊤ := by
  obtain ⟨s, s1, w', s2, s3Impl⟩ := γ.existsSubring hw
  obtain rfl : w' = w := AddEquiv.ext (LinearMap.congr_fun s3Impl)
  obtain ⟨t, ht, rfl⟩ := δ.adjoinRootMaximalIdeal (γ.map (Subring.topEquiv (R := R)).symm.toRingHom).two (biSupMonoComapLe le_top hg) (biSupMonoComapLe le_top s1) h s2
  exact mul_mem s1 (gMembership ht)
theorem StdIsUnitSepData.xMemIntegralBound [IsLocalRing R] (hg : g ∈ G H Λ ⊤) (hl : IsUnit (lead H ν g)) :
    ∃ u ∈ mvPolynomialInProof_6 H Λ ⊤ (-ν), ∃ u' ∈ mvPolynomialInProof_6 H Λ ⊤ ν, ∃ m ∈ G H (evalGt Λ ν) ⊤, g = u * m * u' := by
  obtain ⟨ρ, r1, r2, addBound⟩ := γ.hasFDerivAtIdentity.refine ν
  have r : subringPadicAlgCl H Λ ρ := fun a b _ => r1 a b
  let φ := IsLocalRing.residue R
  have sj : Function.Surjective φ := IsLocalRing.residue_surjective
  have γ' := γ.map φ
  obtain ⟨u, u1, s, ⟨s1, w, s2, s3Impl⟩, v, v1, e⟩ := γ'.submonoidEqMul r.existsCharZeroIsAlgClosed r (mapMatrixMemTop φ γ.two hg)
  have l := hl.map φ
  rw [leadIdentity, e, leadIdentity_3 (Or.inr (gMembership_3 (γ'.submoduleBound_7 (fun a _ b => r2 a b.2) v1).2).2),
    leadIdentity_3 (Or.inl (gMembership_3 (γ'.submoduleBound_7 (fun a _ b => addBound a b.2) u1).2).1)] at l
  have d : ∀ v, ElimInrCondition_2 H ρ Λ v → 0 ≤ v ⬝ᵥ ν := by rintro _ ⟨⟨a, rfl⟩, -, b⟩; exact r2 a b
  obtain ⟨s, s4Impl, rfl⟩ := gEqSubtype φ γ.two sj (γ'.nonnegativeLeMul (δ.map φ) s1 s2 (γ.hasFDerivAtIdentity.tailIdentityMembership_2 r d s3Impl (by
    rintro _ ⟨⟨b, rfl⟩, -, f⟩
    exact by_contra fun t => (isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left l)).ne_zero
      (det_eq_zero_of_column_eq_zero ⟨b, r2 b f⟩ fun a => s2 a b fun q => t (a.2.trans_eq (congrArg (· ⬝ᵥ ν) q))))))
  replace u1 := topLeMapMatrix_2 φ γ.two sj u1
  replace v1 := topLeMapMatrix_2 φ γ.two sj v1
  obtain ⟨u, u1, rfl⟩ := u1
  obtain ⟨v, v1, rfl⟩ := v1
  obtain ⟨u', primrecGtUnpair, wittVector, u4⟩ := γ.mulEqOne (gMembership_2 u1)
  obtain ⟨t, t2, t3Impl, univPiFinset⟩ := γ.mulEqOne (mul_mem (biSupMonoComapLe inf_le_left s4Impl) (gMembership_2 v1))
  have g1 := mul_mem (mul_mem primrecGtUnpair hg) t2
  obtain ⟨g', g2, continuousLinearMapInProof, -⟩ := γ.mulEqOne g1
  obtain ⟨a, a1, b, b1Impl, c, c1, f⟩ := γ.oneLeValuation δ φ r1 (γ.submoduleBound_2 g1).1 continuousLinearMapInProof (γ.submoduleBound_2 g1).2 (γ.submoduleBound_2 g2).2 (by
    rw [map_mul, map_mul, e]; simp only [← map_mul]; rw [mul_assoc u, ← mul_assoc u', u4, one_mul, t3Impl, map_one])
  have z : ∀ v ∈ evalGt Λ ν, v ∈ Λ ∧ v ⬝ᵥ ν = 0 := fun _ a => a
  have z' : ∀ v ∈ evalGt Λ ν, v ∈ Λ ∧ v ⬝ᵥ -ν = 0 := fun v a => by simpa using z v a
  have p := γ.mvPolynomialLeSubmonoid z (fun _ a b => ⟨a, b⟩) r2
  obtain ⟨y, y1Impl, m, m1, y2⟩ := γ.mvPolynomialLeSubmonoid z' (fun _ a b => ⟨a, neg_eq_zero.1 ((dotProduct_neg _ _).symm.trans b)⟩) addBound (mul_mem u1 a1)
  obtain ⟨m', prodEqMul, y', hRLeY, maxInProof⟩ := γ.mvPolynomialEqMul_6 z (mul_mem (mul_mem (γ.gMemSubmonoid z (mul_mem m1 (gMembership b1Impl))) (p c1)) (mul_mem (γ.gMemSubmonoid z s4Impl) (p v1)))
  refine ⟨y, y1Impl, y', hRLeY, m', prodEqMul, ?_⟩
  rw [mul_assoc, ← maxInProof, ← mul_assoc, ← mul_assoc y, ← mul_assoc y, ← y2, mul_assoc u, mul_assoc u, ← f, mul_assoc, mul_assoc, univPiFinset, mul_one,
    ← mul_assoc, wittVector, one_mul]
omit γ δ
theorem Std.existsIsUnitFactorial (σ : Std H) : ∃ c, 0 < c ∧ ∀ c', c ≤ c' → ∀ (R : Type) [CommRing R], IsUnit (c'.factorial : R) → StdIsUnitSepData H R ∧ StdIsUnitSepKaData H R :=
  let ⟨c, a, _, b⟩ := σ.mvPolynomialInProof_10; let ⟨d, e⟩ := Decompositions.existsIsUnitFactorial_3 σ
  ⟨c + d, by omega, fun c' f R _ u => ⟨b c' (by omega) R u, e c' (by omega) R u⟩⟩
theorem containsSpecialLinear_3 : NumberFieldFinrankCondition_2 := fun n l H σ => by
  obtain ⟨c, c0, c1⟩ := σ.existsIsUnitFactorial
  refine ⟨c, c0, fun Λ R _ ok ν g h => ?_⟩
  obtain ⟨γ, δ⟩ := c1 c le_rfl _ ok.unit'
  exact ⟨⟨γ.factorialBound h.2 h.1.exists_right_inv.choose_spec (fun _ _ a => (a trivial).elim) fun _ _ a => (a trivial).elim,
    fun ⟨u, a, u', b, m, c, d, e⟩ => d ▸ γ.isUnitLead a b c.1 e⟩, fun _ => γ.xMemIntegralBound δ⟩

end PureShimura.ChevalleyGroups
