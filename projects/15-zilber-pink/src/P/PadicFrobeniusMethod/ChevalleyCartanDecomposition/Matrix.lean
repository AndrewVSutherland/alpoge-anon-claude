import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.SubmoduleIdentity

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.SplitTorusWeights
open Matrix PureShimura.L PureShimura.ChevalleyGroups PureShimura.LT.A PadicFrobenius PadicFrobenius.K PadicFrobenius.A Complex IsLocalRing Filter
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open Decompositions (subMemSubmodule logBound_4)
open matrixInProof_3 (idealEqFinrank algebraicIndependentEqZero DenEqvCondition)
variable {n l p : ℕ}

def mvPolynomialInProof_9 (H : SingleSubmoduleSpanCoprimeData n l) (ν : Fin n → Fin l → ℤ) (t : Fin n × Fin n × Finset (Fin n) × (Fin n → ℤˣ)) : Fin l → ℤ :=
  (2 : ℤ) • (H.wt t.1 - H.wt t.2.1) - ∑ o ∈ t.2.2.1, ((1 - t.2.2.2 o) * (H.wt t.1 - H.wt t.2.1) ⬝ᵥ ν o) • H.wt o
def submoduleAddSubmonoid (e : Loc p) (H : SingleSubmoduleSpanCoprimeData n l) (k : Fin n) (ν : Fin l → ℤ) (u : Fin l → e.Wˣ) : Prop :=
  (∀ v, e.toRingHomSubtype (subMemSubmodule u v) = (subMemSubmodule u (v - (v ⬝ᵥ ν) • H.wt k)).1) ∧ (∀ a b, H.wt a ≠ H.wt b → IsUnit ((subMemSubmodule u (H.wt a)).1 - subMemSubmodule u (H.wt b))) ∧
    IsUnit ((subMemSubmodule u (H.wt k)).1 ^ (2 * (p - 1)) - 1)
theorem totalDegreeEqAeval_2 (w : SubringCountableCondition) (e : Loc p) {H : SingleSubmoduleSpanCoprimeData n l} {s op m ν h k ν₁} (r : StdProjectionData H s op m ν h) (hk : k ∈ s) (argumentInProof_5 : 8 < p)
    (g : ∀ t, mvPolynomialInProof_9 H ν t ≠ 0 → (2 : ResidueField e.W) ^ (mvPolynomialInProof_9 H ν t ⬝ᵥ ν₁) ≠ 1) {u : Fin l → e.Wˣ} {ζ : Fin n → e.Wˣ} {isOfFinOrderInProof_8 : e.Wˣ} {ε : Fin n → ℤˣ}
    (u1 : ∀ k, e.toRingHomSubtype (u k) = u k) (primrecGtUnpair : ∀ v, residue e.W (subMemSubmodule u v) = 2 ^ (v ⬝ᵥ ((2 : ℤ) • ν₁ - ∑ o ∈ s, (H.wt o ⬝ᵥ ν₁) • ν o)))
    (wittVector : subMemSubmodule u (H.wt k) = 1) (z0 : ∀ j : ℤ, ¬ (p + 1 : ℤ) ∣ j → IsUnit ((isOfFinOrderInProof_8 ^ j).1 - 1))
    (z1Impl : ∀ o ∈ s, o ≠ k → residue e.W (ζ o) = (2 ^ (H.wt o ⬝ᵥ ν₁)) ^ (ε o : ℤ) ∧ e.toRingHomSubtype (ζ o) = ζ o)
    (z2Impl : residue e.W (ζ k) = residue e.W isOfFinOrderInProof_8 ^ (ε k : ℤ) ∧ e.toRingHomSubtype (ζ k) = (ζ k)⁻¹.1) : submoduleAddSubmonoid e H k (ν k) (u * fun j => ∏ o ∈ s, ζ o ^ ν o j) := by
  classical
  have two : (2 : ResidueField e.W) ≠ 0 := by simpa using valueNeZero_142 e.v.hp.1 (residueEqZero_3 w e) two_ne_zero (by simpa using argumentInProof_5.trans' (by norm_num))
  have c := r.arithmeticActionIdentity_3 k (r.rtImpl k hk)
  have L : ∀ v, subMemSubmodule (u * fun j => ∏ o ∈ s, ζ o ^ ν o j) v = subMemSubmodule u v * ∏ o ∈ s, ζ o ^ (v ⬝ᵥ ν o) := fun v => by rw [Decompositions.mulIdentity_225, prodIdentity_43]
  generalize (u * fun j => ∏ o ∈ s, ζ o ^ ν o j) = u' at *
  have SubmoduleParSubalgebraMatrixBindData : subMemSubmodule u' (H.wt k) = ζ k ^ (2 : ℤ) := by
    rw [L, wittVector, one_mul, Finset.prod_eq_single_of_mem k hk fun o a b => by rw [r.inlIdentity_2 hk a b.symm, zpow_zero], c.two]
  have zp : ∀ {F : Type} [CommRing F] (φ : e.W →+* F) (a : e.Wˣ) (j : ℤ), φ (a ^ j).1 = (Units.map (φ : e.W →* F) a ^ j).1 := fun φ a j => by
    rw [← map_zpow]; rfl
  have cardIdentity_2 : ∀ (a : e.Wˣ) (j : ℤ), residue e.W (a ^ j).1 = residue e.W a ^ j := fun a j => (zp _ a j).trans (Units.val_zpow_eq_zpow_val _ _)
  have S1 : ∀ v, e.toRingHomSubtype (subMemSubmodule u' v) = (subMemSubmodule u' v * ζ k ^ (2 * -(v ⬝ᵥ ν k))).1 := fun v => by
    rw [L, ← Finset.mul_prod_erase s _ hk, mul_assoc, mul_right_comm, ← _root_.zpow_add]
    simp only [Units.val_mul, map_mul, outMembership u1, Units.coe_prod, map_prod, zp]
    congr 2
    · rw [show Units.map (e.toRingHomSubtype : e.W →* e.W) (ζ k) = (ζ k)⁻¹ from Units.ext z2Impl.2, _root_.inv_zpow']; congr 2; ring
    · exact Finset.prod_congr rfl fun o a => by
        rw [show Units.map (e.toRingHomSubtype : e.W →* e.W) (ζ o) = ζ o from Units.ext (z1Impl o (Finset.mem_erase.1 a).2 (Finset.mem_erase.1 a).1).2]
  have nz : ∀ j : ℤ, residue e.W (ζ k ^ j).1 = 1 → (p + 1 : ℤ) ∣ j := fun j a => by_contra fun b =>
    ((z0 _ (mt (ε k).dvd_mul_left.1 b)).map (residue e.W)).ne_zero (by rw [map_sub, map_one, cardIdentity_2, _root_.zpow_mul, ← z2Impl.1, ← cardIdentity_2, a, sub_self])
  refine ⟨fun v => ?_, fun a b ne => (residue_ne_zero_iff_isUnit _).1 fun z => ?_, (residue_ne_zero_iff_isUnit _).1 fun z => ?_⟩
  · rw [S1, _root_.zpow_mul, ← SubmoduleParSubalgebraMatrixBindData, sub_eq_add_neg, ← neg_smul, Decompositions.addEqMul_4]
    simp only [subMemSubmodule, ← Finset.prod_zpow, ← _root_.zpow_mul, Pi.smul_apply, smul_eq_mul, mul_comm]
  · rw [← sub_add_cancel (H.wt a) (H.wt b), Decompositions.addEqMul_4, Units.val_mul, ← sub_one_mul, map_mul, map_sub] at z
    replace z := sub_eq_zero.1 ((mul_eq_zero.1 z).resolve_right ((Units.isUnit _).map _).ne_zero)
    have z' := residueIdentity_6 w e z
    rw [S1, Units.val_mul, map_mul, z, map_one e.toRingHomSubtype, map_one, one_mul] at z'
    have mvPolynomialInProof : (H.wt a - H.wt b) ⬝ᵥ ν k = 0 := by
      have := Int.eq_zero_of_abs_lt_dvd (nz _ z') (by
        have := c.valuationLePow a; have := c.valuationLePow b
        rw [sub_dotProduct, abs_lt]; omega)
      omega
    have logDetEqMax : ∀ (s : Finset (Fin n)) (f : Fin n → ℤ), ∏ o ∈ s, (2 : ResidueField e.W) ^ f o = 2 ^ ∑ o ∈ s, f o := fun s f => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s b ih => rw [Finset.prod_insert b, Finset.sum_insert b, zpow_add₀ two, ih]
    refine g (a, b, s, ε) (fun y => ?_) ?_
    · have y0Impl : ∀ o ∈ s, (H.wt a - H.wt b) ⬝ᵥ ν o = 0 := fun o t => by
        have := congrArg (· ⬝ᵥ ν o) y
        simp only [mvPolynomialInProof_9, sub_dotProduct _ (∑ _ ∈ _, _), sum_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct] at this
        rw [Finset.sum_eq_single_of_mem o t fun o' a b => by rw [r.inlIdentity_2 a t b, mul_zero], (r.arithmeticActionIdentity_3 o (r.rtImpl o t)).two] at this
        exact (mul_eq_zero.1 (show (ε o : ℤ) * _ = 0 by linarith)).resolve_left (ε o).ne_zero
      rw [mvPolynomialInProof_9, Finset.sum_eq_zero fun o t => by rw [y0Impl o t, mul_zero, zero_smul], sub_zero] at y
      exact ne (sub_eq_zero.1 ((smul_eq_zero.1 y).resolve_left two_ne_zero))
    · rw [L, Units.val_mul, map_mul, primrecGtUnpair, Units.coe_prod, map_prod, Finset.prod_congr rfl (g := fun o =>
        2 ^ (H.wt o ⬝ᵥ ν₁ * ε o * (H.wt a - H.wt b) ⬝ᵥ ν o)) fun o t => (em (o = k)).elim (fun q => by rw [q, mvPolynomialInProof]; simp) fun q => by
          rw [cardIdentity_2, (z1Impl o t q).1, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_assoc], logDetEqMax, ← zpow_add₀ two, map_one] at z
      rw [← z]
      simp only [mvPolynomialInProof_9, sub_dotProduct _ (∑ _ ∈ _, _), sum_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_sub, dotProduct_sum, dotProduct_smul,
        sub_add, ← Finset.sum_sub_distrib]
      congr 2
      exact Finset.sum_congr rfl fun o _ => by ring
  · rw [SubmoduleParSubalgebraMatrixBindData, map_sub, map_one, sub_eq_zero, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← _root_.zpow_mul] at z
    have := Int.le_of_dvd (by omega) (dvd_sub (dvd_mul_left (p + 1 : ℤ) 4) (nz _ z))
    omega

variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} [Fact p.Prime] {e : padicAlgCl D 𝒞 p}
theorem logBoundIdentity_7 {n l} (H : SingleSubmoduleSpanCoprimeData n l) (u : Fin l → e.Wˣ) : padicIntDistinct e (logBound_4 H u) = logBound_4 H fun k => Units.map (submoduleInProof_37 e.toLoc : e.W →* ℂ) (u k) := logBoundIdentity_3 H (submoduleInProof_37 e.toLoc) u
variable (e) in
def matrixInProof_2 : Prop := ∀ ν (z : e.Wˣ) (k : ℕ), e.toRingHomSubtype z = z → ∃ (θ : FlipCondition D.n ℚ) (u : Fin e.l₀ → e.Wˣ), PIntegralAutomorphism D p θ ∧
  algebraicIndependentEqZero θ D.y₀ = D.y₀ ∧ idealEqFinrank θ * e.P₀ = e.P₀ * padicIntDistinct e (logBound_4 e.H₀ u) ∧ (∀ k, e.toRingHomSubtype (u k) = u k) ∧ ∀ w, (p : e.W) ^ k ∣ (subMemSubmodule u w).1 - (z ^ (w ⬝ᵥ ν)).1 ∧
    ((∀ (σ : valuationSubringArithmeticAction) V, arithmeticRoth e.H₀ e.H₀ (e.P₀⁻¹ * e.P₀.map σ) V → (w ᵥ* V) ⬝ᵥ ν = 0) → subMemSubmodule u w = 1)
variable {s op m ν h k T} (t : mvPolynomialInProof_2 e) (r : StdProjectionData e.H₀ s op m ν h) (rangeLeStar : ∀ a, (∃ o ∈ s, a = o ∨ a = op o) ↔ ∃ σ, subalgebraInProof_9 e.P₀ σ a k) (flipCondition : k ∈ s)
  (hT : integralBound T = Submodule.span ℂ {v | ∃ o ∈ s, v = e.P₀ *ᵥ h o ∨ v = e.P₀ *ᵥ evalIdentity o ∨ v = e.P₀ *ᵥ evalIdentity (op o)})
include t r rangeLeStar flipCondition
theorem mvPolynomialInProof_2.comapEqValuation (valuationSubringInProof_3 : IsAlgebraicLocCondition) (argumentInProof_5 : 8 < p) (hm : ∀ o ∈ s, (m o).natAbs < p) (τ : Fin D.n → e.Wˣ) (η : Fin D.n → ℤˣ)
    (ht : ∀ o ∈ s, e.toRingHomSubtype (τ o) = (τ o ^ (η o : ℤ)).1 ∧ residue e.W (τ o) ^ 4 ≠ 1)
    (ap : ∀ (J : Set (Fin D.n)) (x : MatrixMvPolynomialCondition D.n e.W) (k : ℕ),
      (∀ (σ : valuationSubringArithmeticAction) i j, (e.P₀⁻¹ * e.P₀.map σ) i j ≠ 0 → (i ∈ J ↔ j ∈ J)) → (∀ i, e.toRingHomSubtype (x i) = x i ∧ (i ∉ J → x i = 0)) →
      ∃ (a : MatrixMvPolynomialCondition D.n ℚ) (x' : MatrixMvPolynomialCondition D.n e.W), comapIdentity (isAdicCompleteIdeal a) = (e.P₀ *ᵥ fun i => (e.ι (x' i) : ℂ)) ∧
        ∀ i, e.toRingHomSubtype (x' i) = x' i ∧ (i ∉ J → x' i = 0) ∧ (p : e.W) ^ k ∣ x' i - x i) :
    ∃ y ∈ D.X, ∃ g ∈ U e.H₀ e.w.V.toSubring {v | ∃ a σ, subalgebraInProof_9 e.P₀ σ a k ∧ e.H₀.wt a = v}, ∃ (ζ : Fin D.n → e.Wˣ) (ε : Fin D.n → ℤˣ),
      comapIdentity y = e.P₀ *ᵥ g *ᵥ e.P₀⁻¹ *ᵥ comapIdentity D.y₀ ∧
      comapIdentity y - comapIdentity D.y₀ ∈ Submodule.span ℂ {v | ∃ o ∈ s, v = e.P₀ *ᵥ h o ∨ v = e.P₀ *ᵥ evalIdentity o ∨ v = e.P₀ *ᵥ evalIdentity (op o)} ∧
      (∀ o ∈ s, residue e.W (ζ o) = residue e.W (τ o) ^ (ε o : ℤ) ∧ e.toRingHomSubtype (ζ o) = (ζ o ^ (η o : ℤ)).1) ∧ ∀ σ : valuationSubringArithmeticAction, ∀ o ∈ s, ∃ o' ∈ s, ∃ ε : ℤˣ,
        S σ ((e.P₀ * g) *ᵥ h o) = ((ε : ℤ) : ℂ) • (e.P₀ * g) *ᵥ h o' ∧ σ (submoduleInProof_37 e.toLoc (ζ o)) = submoduleInProof_37 e.toLoc (ζ o') ^ (ε : ℤ) := by
  classical
  have d := t.d
  have f := r.rtImpl k flipCondition
  have valuationEqOne_8 : ∀ z : ℤ, z ≠ 0 → z.natAbs < p → ∃ b : e.W, z * b = 1 ∧ e.toRingHomSubtype b = b := fun z a b => by
    have u := (residue_ne_zero_iff_isUnit (z : e.W)).1 (map_intCast (residue e.W) z ▸ valueNeZero_142 e.v.hp.1 (residueEqZero_3 t.w e.toLoc) a b)
    exact u.exists_right_inv.imp fun c q => ⟨q, u.mul_left_cancel (by rw [q, ← map_intCast e.toRingHomSubtype, ← map_mul, q, map_one])⟩
  obtain ⟨hf, f1, f2⟩ := valuationEqOne_8 2 two_ne_zero (by omega)
  choose! auxTerm m1 prodEqMul using fun o u => valuationEqOne_8 (m o) (r.arithmeticActionIdentity_3 o (r.rtImpl o u)).ne (hm o u)
  choose! ddImpl d1 d2 using fun o u => submoduleIdentity_50 t.w e.toLoc valuationSubringInProof_3 (by omega) (τ o) (η o) (ht o u).1 (ht o u).2
  have subringIdentityColIdentity : ∀ o, e.H₀.wt o ≠ 0 → op (op o) = o := fun o u =>
    (e.H₀.one _ _ (by rw [(r.arithmeticActionIdentity_3 _ (r.arithmeticActionIdentity_3 o u).valueNeZero_32).existsCharZeroIsAlgClosed, (r.arithmeticActionIdentity_3 o u).existsCharZeroIsAlgClosed, neg_neg]) u).symm
  have on : ∀ o ∈ s, op o ∉ s := fun o u v => by
    have c := r.arithmeticActionIdentity_3 o (r.rtImpl o u)
    have c1 := c.j2Impl
    have c2 := c.two
    have := r.inlIdentity_2 v u fun q => by rw [q] at c1; omega
    omega
  obtain ⟨a₁, y, y1Impl, y2⟩ := ap {a | ∃ σ, subalgebraInProof_9 e.P₀ σ a k} (fun a => if a ∈ s then 1 else if op a ∈ s ∧ e.H₀.wt a ≠ 0 then 2 * ddImpl (op a) * auxTerm (op a) else 0) 1
    (fun σ i j q => ⟨fun ⟨_, u⟩ => ⟨_, d.subalgebraInProof_79 (d.subalgebraInProof_67 q ((d.sj σ).countableInProof q ((d.sj _).valueNeZero_45 u f))) u f⟩, fun ⟨_, u⟩ => ⟨_, d.subalgebraInProof_79 q u f⟩⟩) fun i =>
      ⟨by split_ifs with a b; exacts [map_one _, by rw [map_mul, map_mul, d1 _ b.1, prodEqMul _ b.1, map_ofNat], map_zero _], fun q => by
        rw [if_neg fun a => q ((rangeLeStar i).1 ⟨i, a, .inl rfl⟩), if_neg fun a => q ((rangeLeStar i).1 ⟨_, a.1, .inr (subringIdentityColIdentity i a.2).symm⟩)]⟩
  have aevalMemSubmodule : IsAlgebraicCondition_2 e.P₀ fun i => submoduleInProof_37 e.toLoc (y i) := by have := d.comapIdentity_6 a₁; rwa [y1Impl, d.mvPolynomialInProof_3] at this
  obtain ⟨a₀, m₀, n₀⟩ := d.coeffGtNeZero
  have finrankEqProd := d.isOpenMemTarget r m₀ (fun o u => n₀ o (r.rtImpl o u)) aevalMemSubmodule
  have c₀ := d.caImpl (M.comapIdentityMemIntegralBound (submoduleMembership m₀))
  have r₀ := d.comapIdentity_6 a₀
  choose! kkImpl mvPolynomialEqDet k1Impl k2Impl using fun o u => cardEqAlgebraMap t.w e.toLoc (c := coeffGt e.H₀ o (e.P₀⁻¹ *ᵥ comapIdentity (isAdicCompleteIdeal a₀))) (by
    rw [filterIff_4, ad, Matrix.sum_apply]
    exact sum_mem fun i _ => mul_mem (aMembership_26 (t.existsNeZeroInjective (A := e.K) fun w => w.1.2).2 (fun j => LT.comapIdentityIdentity_6 a₀ ▸ SubfieldClass.ratCast_mem e.K (a₀ j)) i)
      (intCast_mem _ _)) (n₀ o (r.rtImpl o u)) (d.coeffGtIdentity_6 r₀ c₀ (d.subalgebraInProof_86 t.mvPolynomialPolynomial_3.1))
  generalize e.P₀⁻¹ *ᵥ comapIdentity (isAdicCompleteIdeal a₀) = x₀ at *
  obtain ⟨N, ⟨y₁, mLeN, z, z1Impl, z2Impl⟩, hN⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (p : ℝ)⁻¹) (by positivity)
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast e.v.hp.1.one_lt))).eventually finrankEqProd).and
      (eventually_all.2 fun o => eventually_gt_atTop (kkImpl o).toNat)).exists
  have existsIsUnitFactorial_2 : (p : ℂ) ^ N ≠ 0 := pow_ne_zero _ (valuationBound_7 e.toLoc)
  push_cast at z1Impl z2Impl
  have hx : ∀ o ∈ s, submoduleInProof_37 e.toLoc (p * (mvPolynomialEqDet o * p ^ (N - kkImpl o - 1).toNat)) = p ^ N * coeffGt e.H₀ o x₀ := fun o u => by
    have := hN o
    rw [k2Impl o u, map_mul, map_mul, map_pow, map_natCast, mul_left_comm, mul_left_comm (_ ^ N), ← pow_succ', ← zpow_natCast, ← zpow_natCast,
      ← zpow_add₀ (valuationBound_7 e.toLoc)]
    congr 2; omega
  have f3Impl : submoduleInProof_37 e.toLoc hf = 2⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [map_ofNat] using congrArg (submoduleInProof_37 e.toLoc) f1)
  have powMemAddSubmonoid : ∀ o ∈ s, (p ^ N * z o) ^ 2 = (p ^ N * coeffGt e.H₀ o x₀) ^ 2 + m o / 2 * submoduleInProof_37 e.toLoc (y o) * submoduleInProof_37 e.toLoc (y (op o)) := fun o u => by
    rw [mul_pow, z1Impl o u, inv_pow]; field_simp
  choose! Z ζ ε e1 e2 e3Impl using fun o u => d2 o u ((p * (mvPolynomialEqDet o * p ^ (N - kkImpl o - 1).toNat)) ^ 2 + m o * hf * y o * y (op o)) (p ^ N * z o)
    (by simp only [map_add, map_mul, map_pow, map_natCast, map_intCast, k1Impl o u, f2, (y2 _).1]) (by
      have q1Impl := (residueIffSub_2 t.w e.toLoc).2 (pow_one (p : e.W) ▸ (y2 o).2.2)
      have q2Impl := (residueIffSub_2 t.w e.toLoc).2 (pow_one (p : e.W) ▸ (y2 (op o)).2.2)
      rw [if_pos u] at q1Impl
      rw [if_neg (on o u), subringIdentityColIdentity o (r.rtImpl o u), if_pos ⟨u, (r.arithmeticActionIdentity_3 o (r.rtImpl o u)).valueNeZero_32⟩] at q2Impl
      rw [map_add, map_pow, map_mul, map_natCast, residueEqZero_3 t.w, zero_mul, zero_pow two_ne_zero, zero_add, map_mul, map_mul, q1Impl, q2Impl, ← map_mul, ← map_mul]
      exact congrArg _ (by push_cast at f1; linear_combination (m o * auxTerm o * ddImpl o) * f1 + ddImpl o * m1 o u))
    (by rw [powMemAddSubmonoid o u, map_add, map_pow, hx o u, map_mul, map_mul, map_mul, f3Impl, map_intCast, div_eq_mul_inv])
  have z0 : ∀ o ∈ s, (p : ℂ) ^ N * z o ≠ 0 := fun o u => e1 o u ▸ ((Z o).isUnit.map _).ne_zero
  obtain ⟨g, g1, g2⟩ := r.aevalIdentity_12 (A := e.w.V.toSubring) (Ψ := {v | ∃ a σ, subalgebraInProof_9 e.P₀ σ a k ∧ e.H₀.wt a = v}) (fun o => p ^ N * coeffGt e.H₀ o x₀)
    (fun i => submoduleInProof_37 e.toLoc (y i)) (fun o => p ^ N * z o) fun o u => by
      obtain ⟨b, hb⟩ := (residue_ne_zero_iff_isUnit (Z o + p * (mvPolynomialEqDet o * p ^ (N - kkImpl o - 1).toNat) : e.W)).1 (by
        simp [residueEqZero_3 t.w, ((Z o).isUnit.map (residue e.W)).ne_zero])
      have q := congrArg (submoduleInProof_37 e.toLoc) hb
      rw [map_add, hx o u, e1 o u] at q
      refine ⟨⟨_, ((rangeLeStar _).1 ⟨o, u, .inl rfl⟩).imp fun _ a => ⟨a, rfl⟩⟩, ⟨_, ((rangeLeStar _).1 ⟨o, u, .inr rfl⟩).imp fun _ a => ⟨a, rfl⟩⟩, z0 o u,
        q ▸ (b.isUnit.map _).ne_zero, powMemAddSubmonoid o u, ?_, ?_⟩
      · simpa [← e1 o u, f3Impl, div_eq_mul_inv] using submoduleMembership_59 e.toLoc (-y o * ((Z o)⁻¹.1 * hf))
      · simpa [← q, div_eq_mul_inv] using submoduleMembership_59 e.toLoc (y (op o) * b⁻¹.1)
  refine ⟨y₁, mLeN, g, g1, ζ, ε, ?_, ?_, e3Impl, fun σ o u => ?_⟩
  · rw [z2Impl, g2 _ (d.caImpl (M.comapIdentityMemIntegralBound e.factorialBound.1.2.2))]
    refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun o u => ?_))
    have := right_ne_zero_of_mul (z0 o u)
    rw [inv_pow]
    match_scalars <;> field_simp
  · simp only [z2Impl, mulVec_add, d.zMod_7, add_sub_cancel_left, mulVec_sum, mulVec_smul, mulVec_sub]
    exact sum_mem fun o u => Submodule.smul_mem _ _ (sub_mem (Submodule.smul_mem _ _ (add_mem (add_mem
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨o, u, .inl rfl⟩)) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨o, u, .inr (.inl rfl)⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨o, u, .inr (.inr rfl)⟩)))) (Submodule.subset_span ⟨o, u, .inl rfl⟩))
  have submoduleInProof_71 : ∀ o ∈ s, (e.P₀ * g) *ᵥ h o = (p ^ N * z o)⁻¹ • ((p : ℂ) ^ N • e.P₀ *ᵥ (coeffGt e.H₀ o x₀ • h o) +
      e.P₀ *ᵥ (submoduleInProof_37 e.toLoc (y o) • evalIdentity o + submoduleInProof_37 e.toLoc (y (op o)) • evalIdentity (op o))) := fun o u => by
    rw [← mulVec_mulVec, g2 _ (r.co o).1, Finset.sum_eq_single_of_mem o u fun o' a b => by rw [(r.co o).2, r.inlIdentity_2 a u b]; simp, (r.co o).2,
      (r.arithmeticActionIdentity_3 o (r.rtImpl o u)).two, ← mulVec_smul, ← mulVec_add, ← mulVec_smul]
    exact congrArg _ (by module)
  obtain ⟨o₁, q⟩ := d.existsSubalgebra σ o
  obtain ⟨_, q'⟩ := (rangeLeStar o).1 ⟨o, u, .inl rfl⟩
  obtain ⟨o', u', q2Impl⟩ := (rangeLeStar o₁).2 ⟨_, d.subalgebraInProof_79 q q' f⟩
  obtain ⟨t1, t2, t3Impl, univPiFinset⟩ := d.sumIdentity_78 r r₀ c₀ aevalMemSubmodule u u' (q2Impl.imp (· ▸ q) (· ▸ q))
  refine ⟨o', u', ?_⟩
  rw [submoduleInProof_71 o u, submoduleInProof_71 o' u', e2 o u, e2 o' u', mapMulMulVecEq, map_add, mapMulMulVecEq, t1, t2, map_inv₀, map_div₀, map_add, map_sub, map_one, map_pow, map_natCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show σ (p ^ N * z o) ^ 2 = (p ^ N * z o') ^ 2 by
    rw [← map_pow, powMemAddSubmonoid o u, powMemAddSubmonoid o' u', map_add, univPiFinset, map_pow, map_mul, mul_pow, t3Impl, map_pow, map_natCast, mul_pow]) with q | q
  · exact ⟨1, by simp [q]⟩
  · exact ⟨-1, by simp [q, inv_neg, sub_eq_add_neg]⟩
include hT
theorem mvPolynomialInProof_2.polynomialMvPolynomial (finrankEqProd : matrixInProof_2 e) {measureInProof_22} (z : ∀ a σ, subalgebraInProof_9 e.P₀ σ a k → e.H₀.wt a ⬝ᵥ measureInProof_22 = 0) {b : e.Wˣ} (c : e.toRingHomSubtype b = b) : ∃ (θ : FlipCondition D.n ℚ) (u : Fin e.l₀ → e.Wˣ),
    PIntegralAutomorphism D p θ ∧ idealEqFinrank θ * e.P₀ = e.P₀ * padicIntDistinct e (logBound_4 e.H₀ u) ∧ (∀ k, e.toRingHomSubtype (u k) = u k) ∧ (∀ w, (p : e.W) ∣ (subMemSubmodule u w).1 - (b ^ (w ⬝ᵥ measureInProof_22)).1) ∧
      subMemSubmodule u (e.H₀.wt k) = 1 ∧ (∀ g ∈ U e.H₀ e.w.V.toSubring {v | ∃ a σ, subalgebraInProof_9 e.P₀ σ a k ∧ e.H₀.wt a = v}, Commute (padicIntDistinct e (logBound_4 e.H₀ u)) g) ∧
      (∀ x ∈ D.submoduleSubmodule T D.y₀, matrixInProof_3.algebraicIndependentEqZero θ x = x) ∧ ∀ α, matrixInProof_3.StepSubmoduleSystemCondition D e.r 3 T α → Commute α θ := by
  obtain ⟨θ, u, a1, -, a2, a3, a4Impl⟩ := finrankEqProd measureInProof_22 b 1 c
  obtain ⟨b1Impl, b2Impl, b3Impl, b4Impl⟩ := t.d.polynomialMvPolynomial r rangeLeStar (r.rtImpl k flipCondition) hT (a2.trans (congrArg _ (logBoundIdentity_7 _ _))) z fun w q =>
    Units.ext ((unitsIdentity_2 _ _ _).symm.trans (by rw [(a4Impl w).2 q]; exact map_one _))
  exact ⟨θ, u, a1, a2, a3, fun w => pow_one (p : e.W) ▸ (a4Impl w).1, Units.ext (injectiveSubmodule e.toLoc ((unitsIdentity_2 _ _ _).trans (by rw [b1Impl]; simp))),
    fun g q => logBoundIdentity_7 e.H₀ u ▸ b2Impl g (monotoneLe (fun i a b _ _ => submonoidSubsetClosureMem_2 a b (Subring.mem_top _)) q), b3Impl, b4Impl _ _⟩
omit t r rangeLeStar flipCondition hT
theorem logBound_264 (w : SubringCountableCondition) (valuationSubringInProof_3 : IsAlgebraicLocCondition) (ap : SubmoduleCardCondition_2) (mulIdentity_5 : MatrixValuationSubringCondition) (finrankEqProd : PtsTailGtCondition) (starIdentity_2 : ValuationSubringTranscendental) (rk : ComapIdentityEvalIdentityCondition) : logBound_19 := fun D C g selImpl => by
  classical
  have d := mulNonsingInvIsUnitIffIsUnitDet D C g
  choose! op m ν hc using fun o (f : g.H₀.wt o ≠ 0) => d.σ.existsTop_2 f
  choose h hh using fun o => existsMvPolynomialValuationBound d.σ (ν o)
  obtain ⟨c₁, h₁⟩ := submoduleEqM valuationSubringInProof_3 (fun (J : Finset _) π => subalgebraInProof_5 g.H.L π ∧ ∀ i, g.H.wt i ≠ 0 → π *ᵥ evalIdentity i = if i ∈ J then evalIdentity i else 0)
    (fun J π π' a b => sub_eq_zero.1 (subalgebraInProof_5.aevalIdentity_13 g.hH.1 (fun y => (a.1 y).sub_left (b.1 y)) fun i f => by rw [sub_mulVec, a.2 i f, b.2 i f, sub_self]))
    fun J π σ a => ⟨a.1.map σ, fun i f => by
      have : S σ (evalIdentity i) = evalIdentity i := funext fun j => show σ (evalIdentity i j) = _ by by_cases e : j = i <;> simp [e]
      rw [← this, ← mulVecDotProductEq_5, a.2 i f, apply_ite (S σ), map_zero]⟩
  obtain ⟨c₂, -, h₂⟩ := ap D C g selImpl
  obtain ⟨c₃, -, h₃⟩ := finrankEqProd D C g selImpl
  obtain ⟨ν₁, c₄, h₄⟩ := aevalIdentity_36 (mvPolynomialInProof_9 g.H₀ ν)
  obtain ⟨diagonalInProof_6, -, h₅, -⟩ := d.σ.mvPolynomialInProof_10
  refine ⟨c₁ + c₂ + c₃ + c₄ + diagonalInProof_6 + 8, by omega, fun p _ e u l F etaleLam i f isHomogeneousIdentity => ?_⟩
  obtain ⟨a1, a2⟩ := h₂ p e u (by omega)
  have nm : matrixInProof_2 e := h₃ p e u (by omega)
  subst u
  have t : mvPolynomialInProof_2 e := ⟨w, d, a1⟩
  replace d := t.d
  replace h₄ := fun a b => h₄ a b _ p e.v.hp.1 (by omega) (residueEqZero_3 w e.toLoc)
  have fr := (matrixIffFrame (s := e.tosubmoduleInProof_7)).1 etaleLam.fr.1
  have q := d.matrixIffValGt fr etaleLam.fr.2.2
  obtain ⟨V, sigmaInProof⟩ := q.sigmaInProof
  obtain ⟨k, a₀⟩ := q.row i
  have f₀ := q.countableInProof a₀ f
  obtain ⟨s, r, flipCondition, rangeLeStar⟩ := d.fixedFieldMemIcc (fun o f => (starIdentity_2 D _ _ _ _ selImpl d o f).2) ⟨d.σ, hc, hh, by simp, by simp⟩ f₀
  obtain ⟨⟨σ₁, notBallCountable⟩, W, w1Impl, w2Impl, submoduleExpSym⟩ := starIdentity_2 D _ _ _ _ selImpl d k f₀
  obtain ⟨k₁, r₁⟩ := d.existsSubalgebra σ₁ k
  have f₁ := (d.sj σ₁).valueNeZero_45 r₁ f₀
  obtain ⟨T, rNeDistBound, hT⟩ := rk D _ _ _ _ s op m ν h k₁ d r f₁ (fun z => notBallCountable (by rw [d.evalIdentityIdentity_25 r₁ f₀, map_smul, z, smul_zero])) fun a =>
    (rangeLeStar a).trans ⟨fun ⟨_, u⟩ => ⟨_, d.subalgebraInProof_79 u (d.subalgebraInProof_67 r₁ f₀) f₁⟩, fun ⟨_, u⟩ => ⟨_, d.subalgebraInProof_79 u r₁ f₀⟩⟩
  obtain ⟨π, cd, isUnitInProof_122, hVNotMem, hDetBoundMulVecLin⟩ := continuousLinearMapProj (detBound e.hH.1) (W := W.map (padicIntDistinct e F).mulVecLin) (by
    rintro x _ ⟨y, u, rfl⟩
    obtain ⟨x, rfl⟩ := fr.surjectiveMulVec x
    exact ⟨_, w1Impl x y u, fr.lm x y⟩)
  obtain ⟨π, rfl⟩ := h₁ p e.toLoc (by omega) (Finset.univ.filter fun j => π *ᵥ evalIdentity j = evalIdentity j) π ⟨cd, fun j u => by
    split_ifs with a
    · exact (Finset.mem_filter.1 a).2
    have b := hVNotMem _ (isUnitInProof_122 (evalIdentity j))
    conv_lhs at b => rw [cd.scalarColumnImage e.hH.1 u, mulVec_smul]
    exact by_contra fun z => a (Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [cd.scalarColumnImage e.hH.1 u, smul_left_injective ℂ z (b.trans (one_smul _ _).symm), one_smul]⟩)⟩
  have valuationLtOne_3 : ∀ j a, submoduleInProof_37 e.toLoc ((π *ᵥ Pi.single j 1) a) = (π.map (submoduleInProof_37 e.toLoc) *ᵥ evalIdentity j) a := fun j a => by simp
  have traceEqZero : subalgebraValuationSubring e.H π i := ⟨injectiveInProof_11 ((mulIdentity_33 _ _).trans (ext_iff_mulVec.2 fun x => (mulVec_mulVec _ _ _).symm.trans (hVNotMem _ (isUnitInProof_122 x)))),
    fun y => injectiveInProof_11 (by
      rw [mulIdentity_33, mulIdentity_33, show padicIntDistinct e (ad e.H.L e.W y) = ad e.H.L ℂ (submoduleInProof_37 e.toLoc ∘ y) from Matrix.ext fun a b =>
        show submoduleInProof_37 e.toLoc _ = _ by simp [ad, Matrix.sum_apply]]
      exact (cd _).eq), funext fun a => injectiveSubmodule e.toLoc (by
        rw [valuationLtOne_3, hVNotMem _ ((Submodule.smul_mem_iff _ a₀).1 ⟨_, w2Impl, (mulVec_mulVec _ _ _).trans (q.scalarColumnImage a₀ f)⟩)]
        by_cases b : a = i <;> simp [b])⟩
  obtain ⟨isOfFinOrderInProof_8, z1Impl, z2Impl⟩ := (valuationSubringInProof_3.2 p e.toLoc (by omega)).2.2
  obtain ⟨two, mapDomainEqDegree⟩ := (residue_ne_zero_iff_isUnit (2 : e.W)).1 (by
    simpa [map_ofNat] using valueNeZero_142 e.v.hp.1 (residueEqZero_3 w e.toLoc) two_ne_zero (by omega))
  have cardIdentity_2 : ∀ (j : ℤ), residue e.W (two ^ j).1 = 2 ^ j ∧ e.toRingHomSubtype (two ^ j).1 = (two ^ j).1 := fun j =>
    ⟨by rw [← map_ofNat (residue e.W) 2, ← mapDomainEqDegree]; exact (congrArg Units.val (map_zpow (Units.map (residue e.W : e.W →* ResidueField e.W)) two j)).trans
          (Units.val_zpow_eq_zpow_val _ _),
      congrArg Units.val ((map_zpow (Units.map (e.toRingHomSubtype : e.W →* e.W)) two j).trans (congrArg (· ^ j) (Units.ext (by simp [mapDomainEqDegree, map_ofNat]))))⟩
  obtain ⟨y, mLeN, g, g1, ζ, ε, y1Impl, y2, e1, e2⟩ := t.comapEqValuation r rangeLeStar flipCondition valuationSubringInProof_3 (by omega) (fun o u => (h₅ (r.arithmeticActionIdentity_3 o (r.rtImpl o u))).trans_lt (by omega))
    (fun o => if o = k then isOfFinOrderInProof_8 else two ^ (e.H₀.wt o ⬝ᵥ ν₁)) (fun o => if o = k then -1 else 1) (fun o u => by
      split_ifs
      · exact ⟨by simpa using z1Impl, fun z => ((z2Impl 4 fun a => by have := Int.le_of_dvd four_pos a; omega).map (residue e.W)).ne_zero (by
          simp [zpow_ofNat, z])⟩
      have : mvPolynomialInProof_9 e.H₀ ν (o, op o, ∅, 1) = (4 : ℤ) • e.H₀.wt o := by rw [mvPolynomialInProof_9, (r.arithmeticActionIdentity_3 o (r.rtImpl o u)).existsCharZeroIsAlgClosed, Finset.sum_empty]; module
      exact ⟨by simpa using (cardIdentity_2 _).2, fun z => h₄ _ (this ▸ smul_ne_zero four_ne_zero (r.rtImpl o u)) (by
        rw [← z, (cardIdentity_2 _).1, ← zpow_natCast, ← _root_.zpow_mul, mul_comm]; exact congrArg _ (this ▸ smul_dotProduct _ _ _))⟩) a2
  obtain ⟨θ₁, u₁, -, b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow, -⟩ := t.polynomialMvPolynomial r rangeLeStar flipCondition hT nm (measureInProof_22 := (2 : ℤ) • ν₁ - ∑ o ∈ s, (e.H₀.wt o ⬝ᵥ ν₁) • ν o) (fun a σ u => by
    obtain ⟨o, v, b⟩ := (rangeLeStar a).2 ⟨σ, u⟩
    have : e.H₀.wt o ⬝ᵥ ((2 : ℤ) • ν₁ - ∑ o ∈ s, (e.H₀.wt o ⬝ᵥ ν₁) • ν o) = 0 := by
      rw [dotProduct_sub, dotProduct_sum, Finset.sum_eq_single_of_mem o v fun o' a b => by rw [dotProduct_smul, r.inlIdentity_2 v a b.symm, smul_zero],
        dotProduct_smul, dotProduct_smul, (r.arithmeticActionIdentity_3 o (r.rtImpl o v)).two, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
    rcases b with rfl | rfl
    exacts [this, by rw [(r.arithmeticActionIdentity_3 o (r.rtImpl o v)).existsCharZeroIsAlgClosed, neg_dotProduct, this, neg_zero]]) (b := two) (by simp [mapDomainEqDegree, map_ofNat])
  obtain ⟨s1, s2, s3Impl⟩ := totalDegreeEqAeval_2 w e.toLoc r flipCondition (by omega) h₄ (ε := ε) (ζ := ζ) b2Impl (fun v => ((residueIffSub_2 w e.toLoc).2 (b3Impl v)).trans (cardIdentity_2 _).1) b4Impl z2Impl
    (fun o u b => by simpa [b, (cardIdentity_2 _).1] using e1 o u) (by simpa using e1 k flipCondition)
  have γ := (mvPolynomialInProof_10 d.σ).1
  obtain ⟨g', g2, gg⟩ := Decompositions.invInv γ.toTwoFamGenSymData g1
  have le : U e.H₀ e.w.V.toSubring {v | ∃ a σ, subalgebraInProof_9 e.P₀ σ a k ∧ e.H₀.wt a = v} ≤ G e.H₀ ⊤ e.w.V.toSubring :=
    monotoneLe fun i a _ _ c => leSupRightMvPolynomialMem a (AddSubgroup.mem_top _) c
  have lm := d.valGt.mul (matrixIff_3.2 (γ.lieInProof_4 (le g1)).2)
  have pp : e.P₀ * g * (g' * e.P₀⁻¹) = 1 := Decompositions.mulEqOne_6 d.r gg
  have hMulEqSubEqZero := mul_eq_one_comm.1 pp
  have aevalMemSubmodule := fun σ => totalDegreeEqAeval r lm pp (fun o => Units.map (submoduleInProof_37 e.toLoc : e.W →* ℂ) (ζ o)) fun o u => by simpa using e2 σ o u
  rw [show diagonal _ = padicIntDistinct e (logBound_4 e.H₀ fun j => ∏ o ∈ s, ζ o ^ ν o j) by
    rw [logBoundIdentity_7, logBound_4]; simp only [map_prod, map_zpow, prodIdentity_43]] at aevalMemSubmodule
  have ra' : ∀ σ : valuationSubringArithmeticAction, (e.P₀ * g * padicIntDistinct e (logBound_4 e.H₀ (u₁ * fun j => ∏ o ∈ s, ζ o ^ ν o j)) * (g' * e.P₀⁻¹)).map σ =
      e.P₀ * g * padicIntDistinct e (logBound_4 e.H₀ (u₁ * fun j => ∏ o ∈ s, ζ o ^ ν o j)) * (g' * e.P₀⁻¹) := fun σ => by
    rw [← Decompositions.logBoundIdentity, mulIdentity_33, ← mul_assoc (_ * g), mul_assoc _ g, ← (pointSubmoduleLePow g g1).eq, ← mul_assoc e.P₀, ← b1Impl, mul_assoc (idealEqFinrank θ₁), mul_assoc (idealEqFinrank θ₁),
      mul_assoc (idealEqFinrank θ₁), Matrix.map_mul, aevalMemSubmodule, show (idealEqFinrank θ₁).map σ = idealEqFinrank θ₁ from Matrix.ext fun i j => map_ratCast σ (θ₁ i j)]
  generalize (u₁ * fun j => ∏ o ∈ s, ζ o ^ ν o j) = u at *
  have c := t.existsNeZeroInjective (A := e.w.V.toSubring) (submoduleMembership_59 e.toLoc)
  have i2Impl : IsUnit (2 : e.w.V.toSubring) := map_ofNat e.ι 2 ▸ (mapDomainEqDegree ▸ two.isUnit).map e.ι
  have en : ∀ u i j, (e.P₀ * g * padicIntDistinct e (logBound_4 e.H₀ u) * (g' * e.P₀⁻¹)) i j ∈ e.w.V.toSubring := fun u =>
    normLeCard (normLeCard (normLeCard c.1 (aMembership_3 i2Impl (le g1))) fun _ _ => submoduleMembership_59 e.toLoc _) (normLeCard (aMembership_3 i2Impl (le g2)) c.2)
  obtain ⟨θ', t1, t2, t3Impl⟩ := mulIdentity_5 D p e.w _ _ y mLeN e.v.hp.1 (matrixIff_3.1 ((lm.mul (matrixIff_3.2 (logBoundIdentity_7 e.H₀ u ▸ Decompositions.logBound_51 _))).mul (lm.fderivIdentity pp))) (by
    rw [mul_assoc, mul_assoc, mul_assoc (_ * g), ← mul_assoc (g' * _), hMulEqSubEqZero, one_mul, ← mul_assoc (padicIntDistinct e _), ← mulIdentity_33, Decompositions.logBoundEqOne,
      show padicIntDistinct e (1 : FlipCondition D.n e.W) = 1 from map_one (submoduleInProof_37 e.toLoc).mapMatrix, one_mul, pp]) ra' (by
    rw [y1Impl, mulVec_mulVec _ e.P₀, ← mulVec_mulVec _ _ (g' * _), mulVec_mulVec _ (g' * _), hMulEqSubEqZero, one_mulVec, ← mulVec_mulVec, logBoundIdentity_7,
      logBoundEqX (d.caImpl (M.comapIdentityMemIntegralBound e.factorialBound.1.2.2))]) fun i j => ⟨en u i j, en u⁻¹ i j⟩
  obtain ⟨g₀, continuousLinearMapInProof, subgroupInProof_2⟩ := q.mulIdentity_50 (monotoneLe (fun i a b _ _ => submonoidSubsetClosureMem_2 a b (Subring.mem_top _)) g2)
  have decayLog : g₀ * padicIntDistinct e F = padicIntDistinct e F * (e.P₀ * (g' * e.P₀⁻¹)) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, subgroupInProof_2, Matrix.mul_assoc, Matrix.mul_assoc, d.r, Matrix.mul_one]
  have fderivEqAdd : ∀ u, padicIntDistinct e F * e.P₀ * padicIntDistinct e (logBound_4 e.H₀ u) = padicIntDistinct e (logBound_4 e.H fun k => subMemSubmodule u (V k)) * (padicIntDistinct e F * e.P₀) := fun u => by
    rw [logBoundIdentity_7, logBoundIdentity_7, sigmaInProof.logBound_4]
    exact congrArg (logBound_4 e.H · * _) (funext fun k => Units.ext (unitsIdentity_2 _ _ _).symm)
  obtain ⟨i', m', ν', ci⟩ := e.hH.1.existsTop_2 f
  clear h₁ h₂ h₃ h₄ a1 a2 e1 e2 aevalMemSubmodule ra' en c b1Impl b2Impl b3Impl b4Impl pointSubmoduleLePow cardIdentity_2 hc hh
  refine ⟨T, θ', fun j => (subMemSubmodule u (e.H.wt j ᵥ* V)).1, π, y, ⟨mLeN, toRMemSubmodule.2 fun φ => ?_⟩, g₀, continuousLinearMapInProof, rNeDistBound, traceEqZero, ⟨t2, t3Impl, matrixIffFrame.2 (fr.cjImpl ((mvPolynomialInProof_10 e.hH.1).1.lieInProof_4 continuousLinearMapInProof)
    (matrixIff_3.1 (lm.mul (d.valGt.fderivIdentity d.r))) (by rw [mul_assoc, ← mul_assoc _ e.P₀, d.natDegreeEqQ, one_mul, pp]) (by simp only [y1Impl, ← mulVec_mulVec]) decayLog), ?_,
      fun a b ne => ?_, fun a z => by simp [z, Decompositions.oneIdentity_16], fun a => ?_⟩, ⟨i, traceEqZero, by simpa only [← sigmaInProof i k a₀] using s3Impl⟩, fun ν₂ b kroneckerMapEqTrace constantCoeffEqAdd => ?_⟩
  · convert toCMemIntegralBound.1 (hT ▸ y2) (φ.comp (reLm.restrictScalars ℚ)) using 1
    exact funext fun j => by simp [comapIdentity]
  · rw [decayLog, t1, Matrix.mul_assoc, mul_assoc, mul_assoc (_ * g), ← mul_assoc (g' * _), hMulEqSubEqZero, one_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, fderivEqAdd]
    simp only [logBound_4, prodZpowProdCommGt, Matrix.mul_assoc]
  · obtain ⟨a', x1⟩ := q.row a
    obtain ⟨b', x2Impl⟩ := q.row b
    simpa only [← sigmaInProof _ _ x1, ← sigmaInProof _ _ x2Impl] using s2 a' b' fun z => ne (q.xIdentityCountableEq x1 x2Impl z)
  · obtain ⟨b, x1⟩ := e.hH.1.rangeMembership_9 ci ⟨a, rfl⟩
    refine ⟨b, ?_, Fin.ext (Int.natCast_inj.1 ?_)⟩
    · beta_reduce
      rw [s1, x1, subIdentity_40, sub_vecMul, smul_vecMul, ← sigmaInProof i k a₀, ← dotProduct_mulVec, q.evalEqFderiv sigmaInProof a₀ ci (r.arithmeticActionIdentity_3 k f₀)]
    · rw [← e.hH.2.2, ← e.hH.2.2, x1, singleIdentity_24, isHomogeneousIdentity, mul_zero, sub_zero]
  obtain ⟨measureInProof_22, rfl, x1, -⟩ := q.lift sigmaInProof ν₂
  obtain ⟨θ, v, v1, v2, v3, gLePow, -, isDedekindDomainHeightOneSpectrum, v6, hCardEqCardFin⟩ := t.polynomialMvPolynomial r rangeLeStar flipCondition hT nm (measureInProof_22 := measureInProof_22) (fun a σ u => by
    have x0 := (sigmaInProof.inlIdentity_2 a₀ measureInProof_22).trans kroneckerMapEqTrace.1
    rcases submoduleExpSym σ with ⟨o, z, x2Impl, powBoundInProof_2⟩ | x2Impl
    · obtain rfl := d.iEqK_2 u (d.subalgebraInProof_32 powBoundInProof_2) f₀
      exact x2Impl.elim (fun x2Impl => x2Impl ▸ x0) fun x2Impl => by rw [Decompositions.eqNegOfAddEqZeroRightNegDotProductEq x2Impl, x0, neg_zero]
    by_cases! o : ∃ j, (padicIntDistinct e F * e.P₀) j a ≠ 0
    · obtain ⟨j, o⟩ := o
      refine (sigmaInProof.inlIdentity_2 o measureInProof_22).trans (kroneckerMapEqTrace.2 j (funext fun b => injectiveSubmodule e.toLoc ((valuationLtOne_3 j b).trans ((congrFun (hDetBoundMulVecLin _ ?_) b).trans (map_zero _).symm))))
      rintro _ ⟨z, powBoundInProof_2, rfl⟩
      have := fr.lm (S σ (e.P₀ *ᵥ evalIdentity k)) z
      rw [x2Impl z powBoundInProof_2, mulVec_zero, d.evalIdentityIdentity_25 u f₀, mulVec_smul, mulVec_mulVec, q.scalarColumnImage o (q.valueNeZero_45 o ((d.sj σ).valueNeZero_45 u f₀)), smul_smul, map_smul,
        LinearMap.smul_apply] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (mul_ne_zero u o)
    · exact x1 a (funext fun j => by simpa using o j)) constantCoeffEqAdd
  refine ⟨θ, _, tendstoGtAtTop_2 (u := fun k => subMemSubmodule v (V k)) fun k => outMembership v3 _, v1, ?_, fun a a' => ?_, injectiveInProof_12 ?_, v6, hCardEqCardFin⟩
  · rw [← Matrix.mul_one (_ * idealEqFinrank θ), ← d.r, ← Matrix.mul_assoc, Matrix.mul_assoc _ (idealEqFinrank θ), v2, ← Matrix.mul_assoc, fderivEqAdd, mulIdentity_33, Matrix.mul_assoc,
      Matrix.mul_assoc, d.r, Matrix.mul_one]
  · rw [logBound_4, SingleSubmoduleSpanCoprimeData.finrankEqSubmodule, diagonal_sub, diagonal_apply, pow_one, Ideal.mem_span_singleton]
    split_ifs
    exacts [by rw [prodZpowProdCommGt, dotProduct_mulVec]; exact gLePow _, dvd_zero _]
  · have x2Impl : idealEqFinrank θ = e.P₀ * padicIntDistinct e (logBound_4 e.H₀ v) * e.P₀⁻¹ := by rw [← v2, mul_assoc, d.r, mul_one]
    have powBoundInProof_2 : Commute (padicIntDistinct e (logBound_4 e.H₀ v)) (padicIntDistinct e (logBound_4 e.H₀ u)) := by
      change _ * _ = _ * _
      rw [← mulIdentity_33, ← mulIdentity_33, Decompositions.logBoundIdentity, Decompositions.logBoundIdentity, mul_comm]
    have powBoundInProof_8 := (((isDedekindDomainHeightOneSpectrum g g1).mul_right powBoundInProof_2).mul_right (isDedekindDomainHeightOneSpectrum g' g2)).eq
    rw [castEqMatrix, castEqMatrix, t1, x2Impl]
    linear_combination (norm := noncomm_ring) e.P₀ * powBoundInProof_8 * e.P₀⁻¹            + e.P₀ * padicIntDistinct e (logBound_4 e.H₀ v) * d.natDegreeEqQ * g * padicIntDistinct e (logBound_4 e.H₀ u) * g' * e.P₀⁻¹ -
      e.P₀ * g * padicIntDistinct e (logBound_4 e.H₀ u) * g' * d.natDegreeEqQ * padicIntDistinct e (logBound_4 e.H₀ v) * e.P₀⁻¹

end PureShimura.PadicEtaleCharts.SplitTorusWeights
