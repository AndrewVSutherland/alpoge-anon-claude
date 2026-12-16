import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.TwoMapMatrix
set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups.Decompositions
open Matrix PureShimura.L
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {R : Type} [CommRing R] {Λ : LtImpl l} {A : Subring R} {Ψ toAffinePoint_50 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : FlipCondition n R}

open IsLocalRing
variable {K : Type} [Field K] {O : ValuationSubring K} {ϖ : Kˣ}
variable (O ϖ) in
structure MemToSubringFacToSubringData : Prop where
  mem : ϖ.1 ∈ O.toSubring
  pow : ∀ r : ℤ, (ϖ ^ r).1 ∈ O.toSubring ↔ 0 ≤ r
  fac : ∀ a : Kˣ, ∃ r : ℤ, ∃ ε ∈ O.toSubring.toSubmonoid.units, a = ϖ ^ r * ε
theorem isUnitMemMaximalIdeal (d : IsNoetherianRingMaximalIdeal O ϖ) : MemToSubringFacToSubringData O ϖ := by
  obtain ⟨finrankEqProd, h, e⟩ := d
  have nu : ¬IsUnit (⟨ϖ.1, h⟩ : O) := (mem_maximalIdeal _).1 (e ▸ Ideal.mem_span_singleton_self _)
  have f : ∀ a : Kˣ, a.1 ∈ O → ∃ r : ℤ, ∃ ε ∈ O.toSubring.toSubmonoid.units, a = ϖ ^ r * ε := fun a ha => by
    obtain ⟨r, b, b1Impl, b2Impl⟩ := WfDvdMonoid.max_power_factor' (a₀ := (⟨a.1, ha⟩ : O)) (fun z => a.ne_zero (congrArg Subtype.val z)) nu
    obtain ⟨ε, rfl⟩ := notMem_maximalIdeal.1 (show b ∉ maximalIdeal O by rw [e, Ideal.mem_span_singleton]; exact b1Impl)
    exact ⟨r, Units.map O.subtype.toMonoidHom ε, ⟨ε.1.2, ε⁻¹.1.2⟩, Units.ext (by simpa using congrArg Subtype.val b2Impl)⟩
  refine ⟨h, fun r => iffSubmoduleIffIntermediateField (A := O.toSubring) h fun z => nu (IsUnit.of_mul_eq_one ⟨_, z⟩ (Subtype.ext ϖ.mul_inv)),
    fun a => (O.mem_or_inv_mem a.1).elim (f a) fun ha => ?_⟩
  obtain ⟨r, ε, p, q⟩ := f a⁻¹ (by rwa [Units.val_inv_eq_inv_val])
  exact ⟨-r, ε⁻¹, inv_mem p, by rw [_root_.zpow_neg, ← mul_inv, ← q, inv_inv]⟩
theorem MemToSubringFacToSubringData.bound (φ : MemToSubringFacToSubringData O ϖ) (g : FlipCondition n K) : ∃ B : ℤ, ∀ a b, ((ϖ ^ B).1 • g) a b ∈ O.toSubring := by
  have : ∀ z : K, ∃ r : ℤ, ∀ B, r ≤ B → (ϖ ^ B).1 * z ∈ O.toSubring := fun z => by
    by_cases h : z = 0
    · exact ⟨0, fun _ _ => by rw [h, mul_zero]; exact zero_mem _⟩
    obtain ⟨z, rfl⟩ := isUnit_iff_ne_zero.2 h
    obtain ⟨r, ε, p, rfl⟩ := φ.fac z
    exact ⟨-r, fun B q => by
      rw [Units.val_mul, ← mul_assoc, ← Units.val_mul, ← _root_.zpow_add]; exact mul_mem ((φ.pow _).2 (by omega)) p.1⟩
  choose r hr using this
  obtain ⟨B, hB⟩ := Finite.exists_le fun p : Fin n × Fin n => r (g p.1 p.2)
  exact ⟨B, fun a b => hr _ B (hB (a, b))⟩
theorem natDegreeIdentity (c : EvalDistinctExpSymCondition H i j m ν) (s : Fin l → ℤ) : 2 * ∑ a, H.wt a ⬝ᵥ ν * H.wt a ⬝ᵥ s = (∑ a, (H.wt a ⬝ᵥ ν) ^ 2) * H.wt i ⬝ᵥ s := by
  simp only [dotProduct.eq_1 _ s, Finset.mul_sum _ _ (_ ⬝ᵥ ν), ← mul_assoc]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_mul, ← mul_assoc, c.form, mul_assoc]
theorem tracePos_3 (c : EvalDistinctExpSymCondition H i j m ν) : 0 < ∑ a, (H.wt a ⬝ᵥ ν) ^ 2 := by
  have := Finset.single_le_sum (fun a _ => sq_nonneg (H.wt a ⬝ᵥ ν)) (Finset.mem_univ i)
  rw [c.two] at this; omega
theorem box (σ : Std H) {B : ℤ} (h : ∀ a, 0 ≤ B + H.wt a ⬝ᵥ ν) : ν ∈ Set.Icc (fun _ => -B) fun _ => B := by
  have : ∀ k, -B ≤ ν k ∧ ν k ≤ B := fun k => by
    obtain ⟨i, hi⟩ := σ.base.1 k
    obtain ⟨j, e⟩ := topInProof σ i
    have p := h i
    have q := h j
    rw [eqNegOfAddEqZeroRightNegDotProductEq e] at q
    rw [hi, single_dotProduct] at p q
    omega
  exact ⟨fun k => (this k).1, fun k => (this k).2⟩
theorem gEqOne (γ : TwoFamGenSymData H R) (h : g ∈ mvPolynomialInProof_6 H Λ ⊤ ν) (h' : g ∈ mvPolynomialInProof_6 H Λ ⊤ (-ν)) : g = 1 :=
  sub_eq_zero.1 (lBound ((mvPolynomialIffSubmodule γ).1 h).2 ((mvPolynomialIffSubmodule γ).1 h').2 fun v a b => by
    have p := a.2; have q := b.2; rw [dotProduct_neg] at q; omega)
theorem mulMemMvPolynomial_3 (γ : TwoFamGenSymData H R) {u} (h : g ∈ G H (evalGt Λ ν) ⊤) (h' : g' ∈ G H (evalGt Λ ν) ⊤) (e : g * g' = 1) (hu : u ∈ mvPolynomialInProof_6 H Λ ⊤ ν) :
    g * u * g' ∈ mvPolynomialInProof_6 H Λ ⊤ ν := by
  obtain ⟨p, q⟩ := (mvPolynomialIffSubmodule γ).1 hu
  refine (mvPolynomialIffSubmodule γ).2 ⟨((logBoundDiagonal γ h).mul p).mul (logBoundDiagonal γ h'), ?_⟩
  rw [show g * u * g' - 1 = g * (u - 1) * g' by rw [mul_sub, sub_mul, mul_one, e]]
  exact mulMemSubmodule (S := mvPolynomialInProof_3 Λ ν 0) (mulMemSubmodule (gMemSubmodule h) q fun v a w b => ⟨add_mem a.1 b.1, by
    rw [add_dotProduct, (subalgebraIff.1 a).2, zero_add]; exact b.2⟩) (gMemSubmodule h') fun v a w b => ⟨add_mem a.1 b.1, by
    rw [add_dotProduct, (subalgebraIff.1 b).2, add_zero]; exact a.2⟩
theorem valuePos_114 (σ : Std H) (h : 0 < H.wt i ⬝ᵥ 1) : 0 ≤ H.wt i := (σ.base.2 i).resolve_right fun f =>
  h.not_ge (Finset.sum_nonpos fun k _ => by simpa using f k)
variable (H Λ) in
def SubmoduleMvPolynomialCondition (ν : Fin l → ℤ) : Prop := ∀ i, H.wt i ∈ Λ → 0 ≤ H.wt i → 0 ≤ H.wt i ⬝ᵥ ν
theorem SubmoduleMvPolynomialCondition.existsCharZeroIsAlgClosed (d : SubmoduleMvPolynomialCondition H Λ ν) (σ : Std H) (i) (_ : H.wt i ≠ 0) (h : H.wt i ∈ {v | v ∈ Λ ∧ 0 < v ⬝ᵥ (-1)}) : H.wt i ∈ Λ ∧ H.wt i ⬝ᵥ ν ≤ 0 := by
  obtain ⟨j, e⟩ := topInProof σ i
  have := d j (topMemRangeBound_2 e h.1) (valuePos_114 σ (by rw [eqNegOfAddEqZeroRightNegDotProductEq e, ← dotProduct_neg]; exact h.2))
  rw [eqNegOfAddEqZeroRightNegDotProductEq e] at this
  exact ⟨h.1, by omega⟩
section
variable (γ' : StdIsUnitSepKaData H O.toSubring) (φ : MemToSubringFacToSubringData O ϖ) {g : FlipCondition n K}
include γ' φ
theorem StdIsUnitSepKaData.toSubringSubtypeEq [IsLocalRing O.toSubring] (factorialBound : SubringIsUnitCondition H O.toSubring Λ) (d : SubmoduleMvPolynomialCondition H Λ ν) (d' : SubmoduleMvPolynomialCondition H Λ μ) (hg : g ∈ G H Λ O.toSubring)
    (h : unpairPair H Λ O.toSubring (H.finrankEqSubmodule ν ϖ) (g * H.finrankEqSubmodule μ ϖ)) : μ = ν := by
  have γ := (γ'.map O.toSubring.subtype).toTwoFamGenSymData
  have σ := γ'.hasFDerivAtIdentity
  obtain ⟨u, a1, s, a2, v, a3, t, a4Impl, v', ackBound_2, rfl⟩ := γ'.rangeFilterEqMul_2 factorialBound (baseElim σ).existsCharZeroIsAlgClosed (baseElim σ).existsCharZeroIsAlgClosed hg
  obtain ⟨u0, b1Impl, b2Impl⟩ := invInv γ a1
  obtain ⟨s0, ⟨c1, w, c2, ω, c3Impl, ofNatCond⟩, ofNatCond_2⟩ := rangeFilter.fderivIdentity γ a2
  obtain ⟨ρ, hρ⟩ := evalIdentity_3 w ν
  have h1 : unpairPair H Λ O.toSubring (u * s * (v * t * v') * H.finrankEqSubmodule μ ϖ) (u * (s * (v * H.finrankEqSubmodule μ ϖ))) := by
    simpa only [mul_assoc] using (((submoduleZMod_26 φ.mem ackBound_2 (d'.existsCharZeroIsAlgClosed σ)).mul t).trans (unpairPair_3 a4Impl)).mul (u * s * v)
  have h2 := (((submoduleZMod_26 φ.mem b1Impl (d.existsCharZeroIsAlgClosed σ)).symm γ).trans ((h.trans h1).mul u0)).mul s0
  rw [← mul_assoc u0, mul_eq_one_comm.1 b2Impl, one_mul, ← mul_assoc s0, mul_eq_one_comm.1 ofNatCond_2, one_mul, c2.finrankEqSubmodule hρ] at h2
  obtain ⟨k, k1Impl, k2Impl⟩ := ((h2.symm γ).trans ⟨s0, c1, rfl⟩).mul (H.finrankEqSubmodule (-ρ) ϖ)
  rw [mul_eq_one_comm.1 (powIdentity_13 ρ ϖ), one_mul] at k2Impl
  have := box σ (ν := μ - ρ) (B := 0) fun a => (φ.pow _).1 (by
    have := aMembership_3 γ'.two k1Impl a a
    rw [← k2Impl, SingleSubmoduleSpanCoprimeData.finrankEqSubmodule, SingleSubmoduleSpanCoprimeData.finrankEqSubmodule, diagonal_mul, mul_diagonal, oneIdentity_67 γ (gMemMvPolynomial_2 a3), one_mul, ← Units.val_mul, ← _root_.zpow_add] at this
    rwa [zero_add, sub_eq_neg_add, dotProduct_add])
  obtain rfl : μ = ρ := sub_eq_zero.1 (le_antisymm this.2 this.1)
  have p : ∀ {ν}, SubmoduleMvPolynomialCondition H Λ ν → ∀ v, ElimInrCondition_2 H 1 Λ v → 0 ≤ v ⬝ᵥ ν := fun d => by rintro _ ⟨⟨i, rfl⟩, a, b⟩; exact d i a (valuePos_114 σ b)
  exact σ.singleEndEq (baseElim σ) (p d) (p d') c3Impl fun v => ofNatCond v ▸ hρ v
theorem StdIsUnitSepKaData.toSubringMembership_3 (hg : g ∈ G H Λ ⊤) : ∃ ν, SubmoduleMvPolynomialCondition H Λ ν ∧ ∃ k ∈ G H Λ O.toSubring, unpairPair H Λ O.toSubring (H.finrankEqSubmodule ν ϖ) (k * g) := by
  have γ := (γ'.map O.toSubring.subtype).toTwoFamGenSymData
  have σ := γ'.hasFDerivAtIdentity
  let D : FlipCondition n K → Prop := fun y => ∃ k ∈ G H Λ O.toSubring, unpairPair H Λ O.toSubring y (k * g)
  have endInProof_3 : ∀ {k y}, k ∈ G H Λ O.toSubring → D y → D (k * y) := fun a ⟨k, b, c⟩ => ⟨_, mul_mem a b, mul_assoc _ k g ▸ c.mul _⟩
  have KillKillData : ∀ {y y'}, unpairPair H Λ O.toSubring y y' → D y → D y' := fun a ⟨k, b, c⟩ => ⟨k, b, (a.symm γ).trans c⟩
  let S : Set (Fin l → ℤ) := {ν | ∃ μ, subringPadicAlgCl H Λ μ ∧ ∃ u ∈ mvPolynomialInProof_6 H Λ (⊤ : Subring K) μ, D (u * H.finrankEqSubmodule ν ϖ)}
  have fin : S.Finite := by
    obtain ⟨B, hB⟩ := φ.bound g
    refine (Set.finite_Icc _ _).subset fun ν ⟨μ, _, u, p, k, q, k', q', e⟩ => box σ (B := B) fun a => (φ.pow _).1 ?_
    have := normLeCard (normLeCard (aMembership_3 γ'.two q) hB) (aMembership_3 γ'.two q') a a
    rwa [mul_smul_comm, smul_mul_assoc, ← e, Matrix.smul_apply, SingleSubmoduleSpanCoprimeData.finrankEqSubmodule, mul_diagonal, oneIdentity_67 γ p, one_mul, smul_eq_mul, ← Units.val_mul,
      ← _root_.zpow_add] at this
  have aevalMemSubmodule_2 : ∀ (ρ) {ε : Kˣ}, ε ∈ O.toSubring.toSubmonoid.units → H.finrankEqSubmodule ρ ε ∈ G H Λ O.toSubring := fun ρ ε p =>
    gMembership (coeffIff.2 ⟨_, fun k => zpow_mem p _, logBoundIdentity_2 ρ ε⟩)
  have ne : S.Nonempty := by
    obtain ⟨u, p, t, q, k, r, e⟩ := γ'.matrixEqSubmodule (baseElim σ) hg
    obtain ⟨v, -, rfl⟩ := coeffIff.1 q
    choose ν ε a b using fun s => φ.fac (v s)
    refine ⟨ν, 1, baseElim σ, u, p, KillKillData ⟨_, mul_mem (gMembership (coeffIff.2 ⟨ε, a, rfl⟩)) r, ?_⟩ ⟨1, one_mem _, .of_eqImpl (one_mul g).symm⟩⟩
    rw [e, logBoundIdentity_2, ← mul_assoc, mul_assoc u, mul_assoc u, logBoundIdentity, ← mul_assoc, show v = (fun s => ϖ ^ ν s) * ε from funext b]
  obtain ⟨ν, ⟨μ, tendstoGtAtTop, u, p, q⟩, valuationBound⟩ := Set.exists_max_image S (fun ν => ∑ a, (H.wt a ⬝ᵥ ν) ^ 2) fin ne
  have h0 : D (H.finrankEqSubmodule ν ϖ) := by
    refine ncardLtSuccSelf σ tendstoGtAtTop.existsCharZeroIsAlgClosed (P := fun ρ => ∀ u ∈ mvPolynomialInProof_6 H Λ (⊤ : Subring K) ρ, u ∈ mvPolynomialInProof_6 H Λ ⊤ μ → D (u * H.finrankEqSubmodule ν ϖ) → D (H.finrankEqSubmodule ν ϖ))
      (fun i ρ ρ₀ ρ' r r' f d ih u p1 p2 q => ?_) (fun ρ h u p1 p2 q => ?_) tendstoGtAtTop u p p q
    swap
    · rwa [gEqOne γ p2 (gMemMvPolynomial_3 p1 fun i _ b => ⟨b.1, h i b.1 b.2⟩), one_mul] at q
    obtain ⟨j, e⟩ := topInProof σ i
    have hi := valueNeZero_39 d.pos.ne'
    obtain ⟨v, hvImpl, a, rfl⟩ := split γ d.mem d.pos p1
    have v0 : v ∈ mvPolynomialInProof_6 H Λ ⊤ ρ₀ := gMemMvPolynomial_3 hvImpl fun a _ c => ⟨c.1, (d.hValuePos_12 a (fun f => c.2.2 (by rw [f])) c.1 c.2.1).1⟩
    have up : ∀ {v : FlipCondition n K}, v ∈ mvPolynomialInProof_6 H Λ ⊤ ρ₀ → v ∈ mvPolynomialInProof_6 H Λ ⊤ ρ' := fun h => gMemMvPolynomial_3 h fun a _ c =>
      let ⟨s, t⟩ := d.aDistinct σ r c.1 c.2; ⟨c.1, (d.hValuePos_12 a s c.1 t).2⟩
    have inlInProof : x H i (-a) ∈ mvPolynomialInProof_6 H Λ ⊤ μ := mvPolynomialMembership_7 d.mem (by rw [dotProduct_neg] at f; omega) trivial
    by_cases ha : a ∈ O.toSubring
    · have z : ∀ b : K, x H i b ∈ G H (evalGt Λ ρ₀) ⊤ := fun b => leSupRightMvPolynomialMem hi ⟨d.mem, d.zero⟩ trivial
      refine ih _ (up (mulMemMvPolynomial_3 γ (z _) (z _) (mul_eq_one_comm.1 (mulEqOne_27 γ hi a)) v0)) (by rw [mul_assoc]; exact mul_mem inlInProof p2) ?_
      simpa only [mul_assoc] using endInProof_3 (leSupRightMvPolynomialMem hi d.mem (neg_mem ha)) q
    obtain ⟨a', e1⟩ : ∃ a', a = (ϖ ^ (H.wt i ⬝ᵥ ν)).1 * a' := ⟨_, (Units.mul_inv_cancel_left _ _).symm⟩
    rw [mul_assoc, e1, ← mulEqPow_4, ← mul_assoc] at q
    by_cases ha' : a' ∈ O.toSubring
    · exact ih v (up v0) (by simpa only [mul_assoc, mulEqOne_27 γ hi, mul_one] using mul_mem p2 inlInProof) (KillKillData ⟨_, leSupRightMvPolynomialMem hi d.mem ha', rfl⟩ q)
    exfalso
    obtain ⟨a', rfl⟩ : IsUnit a' := isUnit_iff_ne_zero.2 fun z => ha' (z ▸ zero_mem _)
    obtain ⟨m, τ, b, c, k, k1Impl, k2Impl⟩ := γ'.matrixGeneralLinearGroup hi d.mem e a' ha'
    obtain ⟨s, ε, p3Impl, rfl⟩ := φ.fac a'
    have s1 : ¬0 ≤ s := fun z => ha' (mul_mem ((φ.pow _).2 z) p3Impl.1)
    have s2 : ¬0 ≤ H.wt i ⬝ᵥ ν + s := fun z => ha (by
      rw [e1, Units.val_mul, ← mul_assoc, ← Units.val_mul, ← _root_.zpow_add]; exact mul_mem ((φ.pow _).2 z) p3Impl.1)
    have := valuationBound (ν + s • τ) ⟨ρ', r', _, mul_mem (up v0) (mvPolynomialMembership_7 (a := (ϖ ^ (H.wt j ⬝ᵥ ν)).1 * b) (topMemRangeBound_2 e d.mem)
      (by have := d.neg; rw [eqNegOfAddEqZeroRightNegDotProductEq e]; omega) trivial), KillKillData ⟨_, mul_mem (aevalMemSubmodule_2 τ p3Impl) k1Impl, by
        rw [k2Impl, ← ofIsomorphicEquiv, ← singleEqMul, smulIdentity, mul_assoc v (x H j _), ← mul_assoc (x H j _) (H.finrankEqSubmodule ν ϖ), ← mulEqPow_4]
        simp only [mul_assoc]⟩ q⟩
    have f1 := natDegreeIdentity c ν
    have f2 := mul_pos (tracePos_3 c) (mul_pos_of_neg_of_neg (not_le.1 s1) (not_le.1 s2))
    have f3Impl : ∑ a, (H.wt a ⬝ᵥ (ν + s • τ)) ^ 2 = ∑ a, (H.wt a ⬝ᵥ ν) ^ 2 + s * (2 * ∑ a, H.wt a ⬝ᵥ τ * H.wt a ⬝ᵥ ν) + s ^ 2 * ∑ a, (H.wt a ⬝ᵥ τ) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
    simp only [f3Impl, f1] at this
    nlinarith
  obtain ⟨ρ, h1, valuationBound⟩ := Set.exists_max_image {ν | D (H.finrankEqSubmodule ν ϖ)} (fun ν => ∑ a, H.wt a ⬝ᵥ ν * H.wt a ⬝ᵥ 1)
    (fin.subset fun ν h => ⟨1, baseElim σ, 1, one_mem _, by rwa [one_mul]⟩) ⟨ν, h0⟩
  refine ⟨ρ, fun i a b => by_contra fun f => ?_, h1⟩
  have hi : H.wt i ≠ 0 := valueNeZero_39 (ν := ρ) (by omega)
  obtain ⟨j, e⟩ := topInProof σ i
  obtain ⟨m, τ, c, hm⟩ := γ'.arithmeticActionIdentity_3 i j hi e
  obtain ⟨s, s1, s2⟩ := γ'.existsTwo c hm
  have s3Impl := mul_mem (mul_mem (leSupRightMvPolynomialMem hi a (one_mem _)) (leSupRightMvPolynomialMem (valueNeZero_30 e hi) (topMemRangeBound_2 e a) s1)) (leSupRightMvPolynomialMem hi a (one_mem _))
  have := valuationBound (ρ - (H.wt i ⬝ᵥ ρ) • τ) (KillKillData ⟨_, s3Impl, s2.finrankEqSubmodule (fun v => by
    simp only [subIdentity_111, sub_dotProduct, smul_dotProduct, dotProduct_sub, dotProduct_smul, c.two, smul_eq_mul]; ring) ϖ⟩ (endInProof_3 s3Impl h1))
  have f1 := natDegreeIdentity c 1
  have f2 := mul_pos (mul_pos (tracePos_3 c) (valuePos_14 b hi)) (neg_pos.2 (not_le.1 f))
  simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at this
  rw [← f1] at f2
  nlinarith
end

theorem inlInrAddBound (factorialBound : NumberFieldFinrankCondition_2) : LieSubmonoidCondition := fun n l H σ => by
  obtain ⟨c, hc⟩ := existsIsLocalRingIsUnit factorialBound σ
  refine ⟨c + 1, by omega, fun Λ K _ O ϖ d ok g hg => ?_⟩
  haveI : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  obtain ⟨γ', b⟩ := hc _ (by omega) _ ok.mvPolynomialIdentity
  have γ := (γ'.map O.toSubring.subtype).toTwoFamGenSymData
  obtain ⟨ν, p, k, q, r⟩ := γ'.toSubringMembership_3 (isUnitMemMaximalIdeal d) hg
  obtain ⟨k', q', e⟩ := mulEqOne γ q
  refine ⟨ν, ⟨p, k', q', ?_⟩, fun μ ⟨p', k1Impl, q1Impl, r1⟩ => γ'.toSubringSubtypeEq (isUnitMemMaximalIdeal d) (b Λ) p p' (mul_mem q q1Impl) (r.trans (mul_assoc k k1Impl _ ▸ unpairPair.mul r1 k))⟩
  have := (r.symm γ).mul k'
  rwa [← mul_assoc, mul_eq_one_comm.1 e, one_mul] at this

end PureShimura.ChevalleyGroups.Decompositions
