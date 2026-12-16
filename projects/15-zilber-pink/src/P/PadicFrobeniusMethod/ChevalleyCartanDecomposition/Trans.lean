import P.PadicFrobeniusMethod.FrobeniusLiftConnections.ComapSubmodule
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.TwoMapMatrix
set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups
open Matrix PureShimura.L
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {R : Type} [CommRing R]
open Decompositions (ProjectiveVarietiesCondition diagonalFMembershipDiagonal StdIsUnitSepKaData subringPadicAlgCl)
variable {ν ν' hZeroGe_7 μ ρ : Fin l → ℤ} {Λ Λ' : LtImpl l} {g g' : FlipCondition n R}

section
variable {R' : Type} [CommRing R'] (φ : R →+* R')
theorem mapMatrixMemTop_2 (h2 : IsUnit (2 : R)) {Ψ} (h : g ∈ U H ⊤ Ψ) : φ.mapMatrix g ∈ U H ⊤ Ψ :=
  (monotoneLe fun i a b c _ => Submonoid.mem_comap.2 (mapMatrixIdentity_3 φ h2 i c ▸ submonoidSubsetClosureMem_2 a b trivial) : _ ≤ (U H ⊤ Ψ).comap φ.mapMatrix) h
theorem mapMatrixMemTop_3 (h : g ∈ T H ⊤) : φ.mapMatrix g ∈ T H ⊤ :=
  (maxBound fun ν u _ _ => Submonoid.mem_comap.2 (mapMatrixEqUnits φ ν u ▸ submonoidSubsetClosureMem ν trivial trivial) : _ ≤ (T H ⊤).comap φ.mapMatrix) h
theorem mapMatrixIdentity_12 (h2 : IsUnit (2 : R)) (s) (a : MatrixMvPolynomialCondition n R) : φ.mapMatrix (F H s a) = F H s fun i => φ (a i) := by
  rw [F, map_list_prod, List.map_map]; exact congrArg (fun f => (s.map f).prod) (funext fun i => mapMatrixIdentity_3 _ h2 i _)
theorem StdIsUnitSepData.gMemM (γ : StdIsUnitSepData H R) {M : Submonoid (FlipCondition n R)} (hx : ∀ i, H.wt i ∈ Λ → 0 < H.wt i ⬝ᵥ ρ → ∀ a, φ a = 0 → x H i a ∈ M)
    (hg : g ∈ mvPolynomialInProof_6 H Λ ⊤ ρ) (h1 : φ.mapMatrix g = 1) : g ∈ M := by
  classical
  have nd := (Finset.univ.filter fun i => H.wt i ∈ mvPolynomialInProof_3 Λ ρ 0).nodup_toList
  have hs : ∀ i, i ∈ (Finset.univ.filter fun i => H.wt i ∈ mvPolynomialInProof_3 Λ ρ 0).toList ↔ H.wt i ∈ mvPolynomialInProof_3 Λ ρ 0 := by simp
  obtain ⟨a, ⟨a1, rfl⟩, -⟩ := γ.centerInvariant (Decompositions.addMemMvPolynomialMem Λ) nd hs (γ.lamIff.1 hg)
  have := ((γ.map φ).centerInvariant (Decompositions.addMemMvPolynomialMem Λ) nd hs (one_mem _)).unique (y₁ := fun i => φ (a i)) (y₂ := 0)
    ⟨fun i b => by simp [a1 i b], h1.symm.trans (mapMatrixIdentity_12 φ γ.two _ a)⟩ ⟨fun _ _ => rfl, by simp [F, oneIdentity_9]⟩
  exact Decompositions.lamMemPow fun i b => hx i ((hs i).1 b).1 ((hs i).1 b).2 _ (congrFun this i)
end
theorem TwoFamGenSymData.matrixEqOne_30 (γ : TwoFamGenSymData H R) (hg : g ∈ mvPolynomialInProof_6 H Λ ⊤ ρ) (h : g ∈ submoduleInProof_7 H R (addSubgroupLam (-ρ))) : g = 1 :=
  sub_eq_zero.1 (lBound (γ.lamIff.1 hg).2 (sub_mem h (diagonalMemSubmodule (zero_mem (addSubgroupLam (-ρ))) _)) fun v a b => by
    have : 0 ≤ v ⬝ᵥ -ρ := b
    have := a.2
    rw [dotProduct_neg] at *; omega)
theorem TwoFamGenSymData.uIdentity_11 (γ : TwoFamGenSymData H R) {u t v : FlipCondition n R} (hu : u ∈ mvPolynomialInProof_6 H Λ ⊤ (-ρ)) (ht : t ∈ T H ⊤) (hvImpl : v ∈ mvPolynomialInProof_6 H Λ ⊤ ρ) (e : u * t * v = 1) :
    u = 1 ∧ t = 1 ∧ v = 1 := by
  obtain ⟨v', v1, v2, -⟩ := γ.invInv hvImpl
  have e1 : u * t = v' := by rw [← mul_one (u * t), ← v2, ← mul_assoc, e, one_mul]
  obtain rfl := γ.matrixEqOne_30 v1 (e1 ▸ mulMemSubmodule (γ.uMemSubmodule hu) (submoduleBound_15 (addSubgroupLam (-ρ)) ht).2 fun _ a _ b => add_mem a b)
  obtain ⟨t', t1, t2, -⟩ := mulEqOne_12 ht
  obtain rfl := γ.matrixEqOne_30 hu (left_inv_eq_right_inv e1 t2 ▸ (submoduleBound_15 _ t1).2)
  exact ⟨rfl, by rwa [one_mul] at e1, by rwa [mul_one] at v2⟩
variable (H Λ) in
def numberFieldHeight (ν ν' : Fin l → ℤ) : Prop := ∃ ω ∈ tailIdentity_2 H Λ, ∀ v, ω v ⬝ᵥ ν' = v ⬝ᵥ ν
theorem numberFieldHeight.symm (h : numberFieldHeight H Λ ν ν') : numberFieldHeight H Λ ν' ν :=
  let ⟨_, a, b⟩ := h; let ⟨ω, c, d, _⟩ := tailIdentityLeSubmonoid a; ⟨ω, c, fun v => (b _).symm.trans (congrArg (· ⬝ᵥ ν') (LinearMap.congr_fun d v))⟩
theorem numberFieldHeight.trans (h : numberFieldHeight H Λ ν ν') (h' : numberFieldHeight H Λ ν' hZeroGe_7) : numberFieldHeight H Λ ν hZeroGe_7 :=
  let ⟨_, a, b⟩ := h; let ⟨_, c, d⟩ := h'; ⟨_, mul_mem c a, fun v => (d _).trans (b v)⟩
theorem monotoneInProof_12 (h : Λ ≤ Λ') : tailIdentity_2 H Λ ≤ tailIdentity_2 H Λ' := Submonoid.closure_mono fun _ ⟨i, j, m, ν, c, s, e⟩ => ⟨i, j, m, ν, c, h s, e⟩
theorem xEqAlgebraMap (ω : subalgebraEnd_2 l) (ν) : ∃ ν', ∀ v, ω v ⬝ᵥ ν = v ⬝ᵥ ν' := ⟨fun k => ω (Pi.single k 1) ⬝ᵥ ν, fun v => by
  conv_lhs => rw [pi_eq_sum_univ' v, map_sum, sum_dotProduct]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_dotProduct, smul_eq_mul]⟩
theorem Std.mvPolynomialEqAdjoin (σ : Std H) (Λ ρ ν) : ∃ ν', numberFieldHeight H Λ ν' ν ∧ ∀ v, ElimInrCondition_2 H ρ Λ v → 0 ≤ v ⬝ᵥ ν' :=
  let ⟨ω, a, b⟩ := σ.valueNonneg_61 Λ ρ ν; let ⟨ν', c⟩ := xEqAlgebraMap ω ν; ⟨ν', ⟨ω, a, c⟩, fun v p => c v ▸ b v p⟩
theorem Std.rangeMembershipStd (σ : Std H) (h : numberFieldHeight H Λ ν ν') {p : ℤ → Prop} (e : ∀ i, p (H.wt i ⬝ᵥ ν')) (i) : p (H.wt i ⬝ᵥ ν) := by
  obtain ⟨ω, a, b⟩ := h
  obtain ⟨j, f⟩ := (σ.rangeMembership a).1 _ ⟨i, rfl⟩
  rw [← b, ← f]; exact e j
theorem Std.evalGt_15 (σ : Std H) {μ μ'} (m : ∀ i, H.wt i ⬝ᵥ μ ≤ 1) (m' : ∀ i, H.wt i ⬝ᵥ μ' ≤ 1) (h : numberFieldHeight H Λ (ν - μ) (ν - μ')) :
    numberFieldHeight H (evalGt Λ ν) μ μ' := by
  obtain ⟨ρ, r1, r2, -⟩ := σ.refine ν
  have k : ∀ {μ}, (∀ i, H.wt i ⬝ᵥ μ ≤ 1) → ∃ η, numberFieldHeight H (evalGt Λ ν) η μ ∧ numberFieldHeight H Λ (ν - η) (ν - μ) ∧ ∀ v, ElimInrCondition_2 H ρ Λ v → 0 ≤ v ⬝ᵥ (ν - η) := fun {μ} m => by
    obtain ⟨ω, a, b⟩ := σ.valueNonneg_61 (evalGt Λ ν) ρ (-μ)
    obtain ⟨η, c⟩ := xEqAlgebraMap ω μ
    refine ⟨η, ⟨ω, a, c⟩, ⟨ω, monotoneInProof_12 inf_le_left a, fun v => ?_⟩, ?_⟩
    · rw [dotProduct_sub, dotProduct_sub, c, sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (Decompositions.subalgebraIff.1 ((σ.rangeMembership a).2 v)).2)]
    rintro _ ⟨⟨i, rfl⟩, p, q⟩
    have := fun z => b _ ⟨⟨i, rfl⟩, Decompositions.subalgebraIff.2 ⟨p, z⟩, q⟩
    have := r2 i q
    have := σ.rangeMembershipStd (p := (· ≤ 1)) ⟨ω, a, c⟩ m i
    simp only [dotProduct_neg, dotProduct_sub, c] at *
    omega
  obtain ⟨η, a1, a2, a3⟩ := k m
  obtain ⟨η', b1Impl, b2Impl, b3Impl⟩ := k m'
  obtain ⟨ω, c, d⟩ := a2.trans (h.trans b2Impl.symm)
  obtain rfl := sub_right_injective (σ.singleEndEq (fun a b _ => r1 a b) a3 b3Impl c d)
  exact a1.symm.trans b1Impl
theorem StdIsUnitSepData.mulIdentity_356 {A : Subring R} (γ : StdIsUnitSepData H A) (h : numberFieldHeight H Λ ν ν') : ∃ s ∈ G H Λ A, ∀ u, s * H.finrankEqSubmodule ν u = H.finrankEqSubmodule ν' u * s := by
  obtain ⟨ω, a, b⟩ := h
  obtain ⟨s, s1, w, s2, rfl⟩ := γ.existsSubring a
  exact ⟨_, Decompositions.generalLinearGroupMembership γ.two s1, (mapMatrixInProof_4 A.subtype s2).finrankEqSubmodule b⟩

variable (γ : StdIsUnitSepData H R) (δ : StdIsUnitSepKaData H R)
include γ δ
theorem StdIsUnitSepData.cardEqLinearMap {R' : Type} [CommRing R'] (φ : R →+* R') [IsLocalHom φ] {M : Submonoid (FlipCondition n R)}
    (hx : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → ∀ a, φ a = 0 → x H i a ∈ M) (ht : ∀ t ∈ T H ⊤, φ.mapMatrix t = 1 → t ∈ M)
    (hg : g ∈ G H Λ ⊤) (h1 : φ.mapMatrix g = 1) : g ∈ M := by
  obtain ⟨g', g1, g2, -⟩ := γ.mulEqOne hg
  obtain ⟨u, a, t, b, v, c, rfl⟩ := γ.oneLeValuation δ φ (fun a b => Decompositions.baseElim (Λ := ⊤) γ.hasFDerivAtIdentity a b trivial) (γ.submoduleBound_2 hg).1 g2 (γ.submoduleBound_2 hg).2 (γ.submoduleBound_2 g1).2 h1
  obtain ⟨e1, e2, e3Impl⟩ := (γ.map φ).uIdentity_11 (mapMatrixMemTop_2 φ γ.two a) (mapMatrixMemTop_3 φ b) (mapMatrixMemTop_2 φ γ.two c) (by rwa [← map_mul, ← map_mul])
  exact mul_mem (mul_mem (γ.gMemM φ (fun i p q => hx i (Decompositions.valueNeZero_39 q.ne') p) a e1) (ht t b e2))
    (γ.gMemM φ (fun i p q => hx i (Decompositions.valueNeZero_39 q.ne') p) c e3Impl)
theorem StdIsUnitSepData.submonoidBound_6 {R' : Type} [CommRing R'] (φ : R →+* R') [IsLocalHom φ] (sj : Function.Surjective φ) :
    submonoidInProof_7 H R' Λ ≤ (submonoidInProof_7 H R Λ).map φ.mapMatrix := by
  rintro g ⟨a, w, b, c⟩
  obtain ⟨s, s1, w', s2, s3Impl⟩ := γ.existsSubring c
  obtain rfl : w' = w := AddEquiv.ext (LinearMap.congr_fun s3Impl)
  obtain ⟨t, ht, rfl⟩ := (δ.map φ).adjoinRootMaximalIdeal ((γ.map φ).map (Subring.topEquiv (R := R')).symm.toRingHom).two a (mapMatrixMemTop φ γ.two s1) b (mapMatrixInProof_4 φ s2)
  exact mul_mem ⟨s, ⟨s1, _, s2, c⟩, rfl⟩ (Submonoid.monotone_map topLeSubmonoid (topLeMapMatrix φ sj ht))
theorem StdIsUnitSepData.submonoidEqMul_3 [IsLocalRing R] (hμ : subringPadicAlgCl H Λ μ) (hν : subringPadicAlgCl H Λ ν) (hg : g ∈ G H Λ ⊤) : ∃ u ∈ mvPolynomialInProof_6 H Λ ⊤ μ, ∃ s ∈ submonoidInProof_7 H R Λ, ∃ y ∈ G H Λ ⊤,
    ∃ v ∈ mvPolynomialInProof_6 H Λ ⊤ ν, (IsLocalRing.residue R).mapMatrix y = 1 ∧ g = u * s * y * v := by
  have sj := IsLocalRing.residue_surjective (R := R)
  obtain ⟨u, u1, s, s1, v, v1, e⟩ := (γ.map (IsLocalRing.residue R)).submonoidEqMul hμ hν (mapMatrixMemTop (IsLocalRing.residue R) γ.two hg)
  replace u1 := topLeMapMatrix_2 _ γ.two sj u1
  replace v1 := topLeMapMatrix_2 _ γ.two sj v1
  replace s1 := γ.submonoidBound_6 δ _ sj s1
  obtain ⟨u, u1, rfl⟩ := u1
  obtain ⟨v, v1, rfl⟩ := v1
  obtain ⟨s, s1, rfl⟩ := s1
  obtain ⟨t, t1, t2, t3Impl⟩ := γ.mulEqOne (mul_mem (gMembership_2 u1) s1.1)
  obtain ⟨v', v2, v3, gLePow⟩ := γ.mulEqOne (gMembership_2 v1)
  refine ⟨u, u1, s, s1, _, mul_mem (mul_mem t1 hg) v2, v, v1, ?_, by rw [mul_assoc, mul_assoc _ v', gLePow, mul_one, ← mul_assoc, t2, one_mul]⟩
  rw [map_mul, map_mul, e]; simp only [← map_mul]; rw [← mul_assoc, t3Impl, one_mul, v3, map_one]

end PureShimura.ChevalleyGroups
