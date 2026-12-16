import P.SiegelModularVarieties.PureShimuraAssembly.SynthInstanceTotalDegreeSmulLe
import P.SiegelModularVarieties.PureShimuraAssembly.CcForallMemMap

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.MaxStepsIsLeTheory
open Matrix Complex PureShimura.L PureShimura.AdelicGaloisAction.ExistsEvalEqIffExistsEqMulSelfTheory
variable {D : Dt} {y : MatrixMvPolynomialCondition D.n ℝ}

theorem commuteInProof_11 (c : D.FiniteDimensionalStarCondition y) (σ : ℂ ≃+* ℂ) (a : ℂ) : Commute ((evalGtIdentity D y a).map σ) (D.ofRealIdentity_2 y) := by
  have k : Commute (σ.symm.mapMatrix (D.ofRealIdentity_2 y)) (D.ofRealIdentity_2 y) := by
    have := mulIdentity_3 (L := D.L) (comapIdentity y) (σ.symm ∘ comapIdentity y)
    rw [show ad D.L ℂ (comapIdentity y) *ᵥ _ = 0 from comapIdentityEqZero c _, valueEqZero] at this
    exact (congrArg (Commute · _) (algebraMapIdentity_2 σ.symm.toRingHom (comapIdentity y))).mpr (sub_eq_zero.1 this.symm).symm
  exact (congrArg (Commute _) (σ.mapMatrix.apply_symm_apply _)).mp ((commuteInProof_21 a k).map σ.mapMatrix).symm
theorem subsemiringDepEqCast (auImpl : SiegelModularVarieties.F.SubfieldCountableCondition) (c : D.FiniteDimensionalStarCondition y) (K : snocLast) [FiniteDimensional ℚ K] [IsGalois ℚ K] (matrixInProof_172 : I ∈ K) (grpOverEqSpan : ∀ i, comapIdentity y i ∈ K) :
    ∃ s : List (ℂ ≃+* ℂ), s.length ≤ Module.finrank ℚ K ∧ (∀ i j, D.natDegreeNeEval_2 y i j ∈ K ∧ D.pm y i j ∈ K) ∧
      (∀ τ : K ≃ₐ[ℚ] K, ∃! i : Fin s.length, ∀ a : K, s.get i a = τ a) ∧ ∀ a ∈ K, a ≠ 0 → ∃ g, D.subsemiringDep D g ∧ valuationStrictBound D g y = y ∧
        g.map Rat.cast = (s.map fun σ : ℂ ≃+* ℂ => (evalGtIdentity D y a).map σ).prod := by
  classical
  let ι : FlipCondition D.n K →+* FlipCondition D.n ℂ := (algebraMap K ℂ).mapMatrix
  have inj : Function.Injective ι := map_injective (algebraMap K ℂ).injective
  have smImpl : ∀ a ∈ K, ∀ M ∈ ι.range, a • M ∈ ι.range := fun a h _ ⟨M, e⟩ => e ▸ ⟨(⟨a, h⟩ : K) • M, rfl⟩
  have tendstoGtAtTop : D.ofRealIdentity_2 y ∈ ι.range := ⟨ad D.L K fun i => ⟨_, grpOverEqSpan i⟩, algebraMapIdentity_2 _ _⟩
  have k2Impl : (2 : ℂ)⁻¹ ∈ K := inv_mem (ofNat_mem K 2)
  have r1 : D.natDegreeNeEval_2 y ∈ ι.range := neg_mem (smImpl _ k2Impl _ (add_mem (smImpl _ matrixInProof_172 _ tendstoGtAtTop) (pow_mem tendstoGtAtTop 2)))
  have r2 : D.pm y ∈ ι.range := smImpl _ k2Impl _ (sub_mem (smImpl _ matrixInProof_172 _ tendstoGtAtTop) (pow_mem tendstoGtAtTop 2))
  have en : ∀ M ∈ ι.range, ∀ i j, M i j ∈ K := fun _ ⟨M, e⟩ i j => e ▸ (M i j).2
  choose s hs using fun τ : K ≃ₐ[ℚ] K => (auImpl K.toSubfield (Finsupp.Countable.of_moduleFinite (R := ℚ) (M := K))).1
    ((algebraMap K ℂ).comp (τ : K →+* K))
  replace hs : ∀ (τ : K ≃ₐ[ℚ] K) (a : K), s τ a = τ a := hs
  have cm := fun σ a b => commuteInProof_21 b (commuteInProof_11 c σ a)
  obtain ⟨l, l1, l2Impl⟩ : ∃ l : List (K ≃ₐ[ℚ] K), l.Nodup ∧ ∀ τ, τ ∈ l :=
    ⟨Finset.univ.toList, Finset.nodup_toList _, fun τ => Finset.mem_toList.2 (Finset.mem_univ τ)⟩
  refine ⟨l.map s, (List.length_map _).trans_le (l1.length_le_card.trans AlgEquiv.card_le),
    fun i j => ⟨en _ r1 i j, en _ r2 i j⟩, fun τ => ?_, fun a isNonarchimedeanFactorial a0 => ?_⟩
  · obtain ⟨i, p, rfl⟩ := List.getElem_of_mem (l2Impl τ)
    refine ⟨⟨i, by simpa using p⟩, fun a => by simp [hs], fun j k => Fin.ext ((l1.getElem_inj_iff (hi := by
      simpa using j.2) (hj := p)).1 (AlgEquiv.ext fun a => Subtype.ext (by simpa [hs] using k a)))⟩
  obtain ⟨m, hm⟩ : evalGtIdentity D y a ∈ ι.range := add_mem (add_mem (smImpl _ isNonarchimedeanFactorial _ r1) (smImpl _ (inv_mem isNonarchimedeanFactorial) _ r2))
    (sub_mem (sub_mem (one_mem _) r1) r2)
  have e : ∀ τ : K ≃ₐ[ℚ] K, (evalGtIdentity D y a).map (s τ) = ι (m.map τ) := fun τ => hm ▸ Matrix.ext fun i j => hs τ _
  have mp : ∀ ρ τ : K ≃ₐ[ℚ] K, (ρ : K →+* K).mapMatrix (m.map τ) = m.map (ρ * τ) := fun _ _ => rfl
  have c2 : ∀ ρ τ : K ≃ₐ[ℚ] K, Commute (m.map ρ) (m.map τ) := fun ρ τ => by
    have := Commute.map (Commute.of_map inj (x := m.map (τ⁻¹ * ρ)) (y := m) (by
      rw [← e, hm]; exact cm _ a a)) (τ : K →+* K).mapMatrix
    rwa [mp, mul_inv_cancel_left] at this
  choose g hg using fun i j => (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ)
    ((l.map fun τ : K ≃ₐ[ℚ] K => m.map τ).prod i j)).2 fun ρ => congrFun (congrFun ((map_list_prod
      (ρ : K →+* K).mapMatrix _).trans (List.Perm.prod_eq' (by
        rw [List.map_map, show _ ∘ _ = (fun τ : K ≃ₐ[ℚ] K => m.map τ) ∘ (ρ * ·) from funext (mp ρ), ← List.map_map]
        exact ((List.perm_ext_iff_of_nodup l1 (l1.map (mul_right_injective ρ))).2 fun τ => iff_of_true (l2Impl τ)
          (List.mem_map.2 ⟨ρ⁻¹ * τ, l2Impl _, mul_inv_cancel_left _ _⟩)).map _)
        (List.pairwise_map.2 (List.pairwise_of_forall c2))).symm) i) j
  have eg : (of g).map (Rat.cast : ℚ → ℂ) = ((l.map s).map fun σ : ℂ ≃+* ℂ => (evalGtIdentity D y a).map σ).prod := by
    rw [List.map_map, show (fun σ : ℂ ≃+* ℂ => (evalGtIdentity D y a).map σ) ∘ s = ι ∘ fun τ : K ≃ₐ[ℚ] K => m.map τ from funext e,
      ← List.map_map, ← map_list_prod]
    exact Matrix.ext fun i j => (map_ratCast (algebraMap K ℂ) _).symm.trans (congrArg (algebraMap K ℂ) (hg i j))
  obtain ⟨g1, g2, continuousLinearMapInProof⟩ : MvPolynomialIsHomogeneousCondition D.L ((of g).map (Rat.cast : ℚ → ℂ)) ∧ IsUnit ((of g).map (Rat.cast : ℚ → ℂ)) ∧
      (of g).map (Rat.cast : ℚ → ℂ) *ᵥ comapIdentity y = comapIdentity y := by
    rw [eg]
    refine List.prod_induction (fun M => MvPolynomialIsHomogeneousCondition D.L M ∧ IsUnit M ∧ M *ᵥ comapIdentity y = comapIdentity y) (fun M M' p q => ⟨p.1.mul q.1,
      p.2.1.mul q.2.1, by rw [← mulVec_mulVec, q.2.2, p.2.2]⟩) ⟨fun x => by rw [one_mul, mul_one, one_mulVec], isUnit_one,
        one_mulVec _⟩ fun M k => ?_
    obtain ⟨σ, -, rfl⟩ := List.mem_map.1 k
    obtain ⟨h1, h2⟩ := powIdentityCharZero c.1 a0
    have z : evalGtIdentity D y a *ᵥ (σ.symm ∘ comapIdentity y) = σ.symm ∘ comapIdentity y := by
      rw [addMulVecSubMulVecEq a (s := 0) (by rw [homogeneousComponentEqBind, smul_mulVec, show ad D.L ℂ (comapIdentity y) *ᵥ _ = 0 from comapIdentityEqZero c _, smul_zero, zero_smul])]
      simp [subMemSubmodule]
    refine ⟨mapMatrixInProof σ.symm.toRingHom ((congrArg _ (σ.mapMatrix.symm_apply_apply _)).mpr h1),
      (IsUnit.of_mul_eq_one _ h2).map σ.mapMatrix, funext fun i => ?_⟩
    have := σ.toRingHom.map_mulVec (evalGtIdentity D y a) (σ.symm ∘ comapIdentity y) i
    rw [z, show σ.toRingHom ∘ σ.symm ∘ comapIdentity y = comapIdentity y from funext fun j => σ.apply_symm_apply _] at this
    exact this.symm.trans (σ.apply_symm_apply _)
  have fx : matrixInProof_4 (of g) *ᵥ y = y := funext fun i => ofReal_injective (congrFun ((comapIdentityEqOfReal _ y).trans ((congrArg (· *ᵥ comapIdentity y)
    (Matrix.ext fun i j => ofReal_ratCast _)).trans continuousLinearMapInProof)) i)
  exact ⟨of g, idealIsGeneral c.1 g1 g2 fx, fx, eg⟩

end PureShimura.H.MaxStepsIsLeTheory

namespace PureShimura.HeckeWronskians.PairwiseOfForallProdEqTheory
open Matrix Complex Polynomial PureShimura.L PureShimura.H PureShimura.H.MaxStepsIsLeTheory
open PureShimura.N.LeOrderSmulMonomialOneEqTheory (mvPowerSeries_3 sumMembership_10 posOfMulPosLeftPowDvdPow zeroLePosOfMulPosLeft)
open PureShimuraBounds (A ContainsSpecialLinearImpl)
variable {n d e R j T Z : ℕ} {D : Dt} {y : MatrixMvPolynomialCondition D.n ℝ} {K : snocLast} {a : ℂ} {f : ℤ[X]}

theorem primrecEqAdd {a b : ℕ} (z : 2 ≤ Z) (p : a ≤ Z ^ d) (q : b ≤ Z ^ e) : a + b ≤ Z ^ (d + e + 1) := by
  have := p.trans (Nat.pow_le_pow_right (by omega) (d.le_add_right e))
  have := q.trans (Nat.pow_le_pow_right (by omega) (e.le_add_left d))
  have := Nat.mul_le_mul_left (Z ^ (d + e)) z
  rw [pow_succ]
  omega
theorem inrGtEqMatrix {a b : ℕ} (p : a ≤ Z ^ d) (q : b ≤ Z ^ e) : a * b ≤ Z ^ (d + e) := (Nat.mul_le_mul p q).trans_eq (pow_add ..).symm
theorem mulIdentity_5 (z : 2 ≤ Z) (k : ℕ) : k ≤ Z ^ k := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left z k)
theorem evalLePow_3 {x : ℤ} (d : f.natDegree ≤ T) (c : ∀ i, |f.coeff i| ≤ T) (z : 2 ≤ Z) (h : x.natAbs ≤ Z ^ e) :
    (f.eval x).natAbs ≤ Z ^ ((T + 1) * T + e * T) := by
  have h' : |x| ≤ (Z : ℤ) ^ e := by rw [← Int.natCast_natAbs]; exact_mod_cast h
  have : |f.eval x| ≤ ((T + 1) * T : ℕ) * ((Z : ℤ) ^ e) ^ T := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le d)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (T * ((Z : ℤ) ^ e) ^ T) fun i m => ?_).trans_eq
      (by simp [mul_assoc]))
    rw [abs_mul, abs_pow]
    exact mul_le_mul (c i) ((pow_le_pow_left₀ (abs_nonneg _) h' i).trans (pow_le_pow_right₀ (one_le_pow₀ (by omega))
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 m)))) (by positivity) (by positivity)
  refine le_trans ?_ (inrGtEqMatrix (mulIdentity_5 z _) (pow_mul Z e T).ge)
  rw [← Int.natCast_natAbs] at this
  exact_mod_cast this
theorem tLeNatAbs {x : ℤ} (d : f.natDegree ≤ T) (c : ∀ i, |f.coeff i| ≤ T) (z : 2 ≤ Z) (h : x.natAbs ≤ Z ^ e) (h0 : f.eval x ≠ 0) :
    ∃ a : ℤ, T ≤ a.natAbs ∧ a.natAbs ≤ Z ^ (e + ((T + 1) * T + e * T + (T + e + 1)) + 1) ∧ f.eval x ∣ f.eval a := by
  have u := Nat.le_mul_of_pos_left (T + x.natAbs) (Int.natAbs_pos.2 h0)
  have v := primrecEqAdd z h (inrGtEqMatrix (evalLePow_3 d c z h) (primrecEqAdd z (mulIdentity_5 z T) h))
  have w : f.eval x ∣ ((f.eval x).natAbs * (T + x.natAbs) : ℕ) := Int.dvd_natCast.2 (dvd_mul_right _ _)
  generalize (f.eval x).natAbs * (T + x.natAbs) = p at u v w
  exact ⟨x + p, by omega, le_trans (by omega) v, by
    simpa using ((w.trans (dvd_of_eq (add_sub_cancel_left x p).symm)).trans (sub_dvd_eval_sub (x + p) x f)).add (dvd_refl _)⟩
theorem aevalEquivEqMinpoly (factorialBoundIdentity : ContainsSpecialLinearImpl R) (m : f.Monic) (d : f.natDegree ≤ A 1 R) (r : ∀ z : ℂ, aeval z f = 0 → PureShimuraBounds.IsAlgebraicSubringCondition (A 1 R) z) (i : ℕ) :
    |f.coeff i| ≤ A 4 R := by
  have b := coeff_bdd_of_roots_le (B := A 1 R + 1) (Int.castRingHom ℂ) m (IsAlgClosed.splits _) d
    (fun z k => (PureShimuraBounds.K.ForAllDataInProof.denIsIntegral _ z (r z ((eval_map_algebraMap f z).symm.trans (isRoot_of_mem_roots k)))).1) i
  rw [coeff_map, eq_intCast, Complex.norm_intCast, max_eq_left (le_add_of_nonneg_left (Nat.cast_nonneg _))] at b
  have : (A 1 R + 1) ^ A 1 R * (A 1 R).choose (A 1 R / 2) ≤ A 4 R := PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity (PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity (PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity le_rfl
    (PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide))) (PureShimuraBounds.ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (by decide))) ((Nat.choose_le_two_pow _ _).trans
      (PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity (PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide)) (PureShimuraBounds.ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (by decide))))
  exact_mod_cast b.trans (show _ ≤ (A 4 R : ℝ) by exact_mod_cast this)
theorem monicXPowAddCTwoNeZero (factorialBoundIdentity : ContainsSpecialLinearImpl R) : PureShimuraBounds.IsAlgebraicSubringCondition R I := ⟨X ^ 2 + C 1, (monic_X_pow_add_C 1 two_ne_zero).ne_zero,
  natDegree_X_pow_add_C.trans_le (le_trans (by decide) factorialBoundIdentity), fun i => by
    have : 65536 ≤ R := factorialBoundIdentity
    rw [coeff_add, coeff_X_pow, coeff_C, abs_le]
    split_ifs <;> omega, by simp⟩

theorem existsToRingHomToRatAlgHom (K : snocLast) [IsGalois ℚ K] (σ : ℂ ≃+* ℂ) : ∃ τ : K ≃ₐ[ℚ] K, ∀ a : K, σ a = τ a :=
  ⟨σ.toRingHom.toRatAlgHom.restrictNormal' K, fun a => (σ.toRingHom.toRatAlgHom.restrictNormal_commutes K a).symm⟩
theorem elimIsIntegral [IsGalois ℚ K] (σ : ℂ ≃+* ℂ) (h : mvPowerSeries_3 K d a) : mvPowerSeries_3 K d (σ a) :=
  ⟨(existsToRingHomToRatAlgHom K σ).elim fun τ e => (congrArg (· ∈ K) (e ⟨a, h.1⟩)).mpr (τ _).2, (congrArg (IsIntegral ℤ) ((map_mul σ _ _).trans
    (by rw [map_natCast]))).mp (h.2.1.map σ.toRingHom.toIntAlgHom), fun τ => h.2.2 (σ.trans τ)⟩
theorem oneApplyExacts (d0 : 0 < d) (i j : Fin n) : mvPowerSeries_3 K d ((1 : FlipCondition n ℂ) i j) := by
  rw [one_apply]
  split
  exacts [posOfMulPosLeftPowDvdPow d0, zeroLePosOfMulPosLeft]
theorem prodInProof_4 (L : List (FlipCondition n ℂ)) (h : ∀ M ∈ L, ∀ i j, mvPowerSeries_3 K d (M i j)) (i j : Fin n) :
    mvPowerSeries_3 K ((d * (n + 1)) ^ L.length) (L.prod i j) := by
  induction L generalizing i with
  | nil => exact oneApplyExacts one_pos i j
  | cons M L ih =>
    rw [List.prod_cons, List.length_cons, pow_succ', mul_right_comm, mul_apply]
    exact sumMembership_10 (fun k _ => (h M List.mem_cons_self i k).mul (ih (fun M m => h M (List.mem_cons_of_mem _ m)) k)) (by simp)
theorem leRflMatrix_3 (b : mvPowerSeries_3 K d a) (b' : mvPowerSeries_3 K d a⁻¹) (p : ∀ i j, mvPowerSeries_3 K e (D.natDegreeNeEval_2 y i j) ∧ mvPowerSeries_3 K e (D.pm y i j)) (d0 : 0 < d) (e0 : 0 < e)
    (i j : Fin D.n) : mvPowerSeries_3 K (d * 2 * e * 2 * 2) (evalGtIdentity D y a i j) := by
  refine (congrArg _ ?_).mp ((((b.add (posOfMulPosLeftPowDvdPow d0).existsCharZeroIsAlgClosed le_rfl).mul (p i j).1).add
    ((b'.add (posOfMulPosLeftPowDvdPow d0).existsCharZeroIsAlgClosed le_rfl).mul (p i j).2) le_rfl).add (oneApplyExacts (by positivity) i j) le_rfl)
  simp only [evalGtIdentity, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring
theorem denContainsSpecialLinear {x : ℚ} (d0 : 0 < d) (h : mvPowerSeries_3 K d x) : x.den ∣ d ∧ ∀ {R j}, ContainsSpecialLinearImpl R → d ≤ A j R → PureShimuraBounds.IsAlgebraicSubringCondition (A (j + 2) R) x := by
  obtain ⟨w, e : (w : ℚ) = _⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := ℂ)
    (x := d * x)).1 (by simpa using h.2.1))
  have e' : x = w / (d : ℤ) := by rw [e, Int.cast_natCast, mul_div_cancel_left₀ _ (by positivity)]
  refine ⟨Int.natCast_dvd_natCast.1 (by rw [e', ← Rat.divInt_eq_div]; exact Rat.den_dvd _ _), fun factorialBoundIdentity l => ?_⟩
  have b : |x| ≤ d := by exact_mod_cast (norm_ratCast x).ge.trans (h.2.2 (.refl ℂ))
  have c : |w| ≤ (d * d : ℕ) := by
    have : |(w : ℚ)| ≤ d * d := by rw [e, abs_mul, Nat.abs_cast]; gcongr
    exact_mod_cast this
  refine PureShimuraBounds.K.P.memLiftsLiftsIffCoeffLifts (Rat.castHom ℂ) ?_
  rw [e', map_div₀, map_intCast, map_intCast]
  exact PureShimuraBounds.submoduleInProof_11.addLtR factorialBoundIdentity (PureShimuraBounds.AckLeAckLtAckRightTheory.subringInProof_14 (c.trans (Int.ofNat_le.2 (PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity l l))) (PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide)))
    (PureShimuraBounds.AckLeAckLtAckRightTheory.subringInProof_14 ((Nat.abs_cast d).trans_le (Int.ofNat_le.2 (PureShimuraBounds.ValInvImpTheory.up l (Nat.le_succ _)))) (PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide)))

def ComapIdentityIsGaloisCondition (D : Dt) (y : MatrixMvPolynomialCondition D.n ℝ) (v : MatrixMvPolynomialCondition D.n ℂ) : Prop := ∃ s : ℂ, (s = 0 ∨ s = 1 ∨ s = -1) ∧ homogeneousComponentEqBind D.L (comapIdentity y) *ᵥ v = s • v
theorem isGaloisProdEq (a : ℂ) : subMemSubmodule a 0 = 1 ∧ subMemSubmodule a 1 = a⁻¹ ∧ subMemSubmodule a (-1) = a := by norm_num [subMemSubmodule]
theorem prodIdentity_95 [IsGalois ℚ K] {v : MatrixMvPolynomialCondition D.n ℂ} (d0 : 0 < d) (b : mvPowerSeries_3 K d a) (b' : mvPowerSeries_3 K d a⁻¹) (p : ∀ σ : ℂ ≃+* ℂ, ComapIdentityIsGaloisCondition D y (σ ∘ v))
    (L : List (ℂ ≃+* ℂ)) : ∃ l, mvPowerSeries_3 K (d ^ L.length) l ∧ (L.map fun σ : ℂ ≃+* ℂ => (evalGtIdentity D y a).map σ).prod *ᵥ v = l • v := by
  induction L with
  | nil => exact ⟨1, posOfMulPosLeftPowDvdPow one_pos, (one_mulVec v).trans (one_smul _ v).symm⟩
  | cons σ L ih =>
    obtain ⟨l, h, e⟩ := ih
    obtain ⟨s, m, k⟩ := p σ.symm
    refine ⟨l * σ (subMemSubmodule a s), h.mul (elimIsIntegral σ ?_), ?_⟩
    · rcases m with rfl | rfl | rfl
      exacts [(congrArg _ (isGaloisProdEq a).1).mpr (posOfMulPosLeftPowDvdPow d0), (congrArg _ (isGaloisProdEq a).2.1).mpr b', (congrArg _ (isGaloisProdEq a).2.2).mpr b]
    rw [List.map_cons, List.prod_cons, ← mulVec_mulVec, e, mulVec_smul, mul_smul]
    refine congrArg _ (funext fun i => ?_)
    have := σ.toRingHom.map_mulVec (evalGtIdentity D y a) (σ.symm ∘ v) i
    rw [addMulVecSubMulVecEq a k, show σ.toRingHom ∘ σ.symm ∘ v = v from funext fun j => σ.apply_symm_apply _] at this
    exact this.symm.trans ((map_mul σ _ _).trans (congrArg _ (σ.apply_symm_apply _)))
theorem polynomialMvPolynomial_3 {O : ValuationSubring ℂ} {H H' M : FlipCondition n ℂ} (h1 : H ∈ algebraMapLeMul _ O.toSubring) (h2 : H' ∈ algebraMapLeMul _ O.toSubring) (i : H * H' = 1)
    {v : MatrixMvPolynomialCondition n ℂ} {κ μ : ℂ} (v0 : v ≠ 0) (padicAlgCl_21 : κ ≠ 0) (a : M *ᵥ v = κ • v) (b : (H * M) *ᵥ v = μ • v) :
    O.valuation μ = O.valuation κ := by
  have : Nonempty (Fin n) := (Function.ne_iff.1 v0).nonempty
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => O.valuation (v j)
  have j0Impl : 0 < O.valuation (v j) := (Function.ne_iff.1 v0).elim fun i e => (O.valuation.pos_iff.2 e).trans_le (hj i)
  have k : ∀ M ∈ algebraMapLeMul _ O.toSubring, O.valuation ((M *ᵥ v) j) ≤ O.valuation (v j) := fun M m => by
    rw [mulVec, dotProduct]
    exact O.valuation.map_sum_le fun i _ => (map_mul _ _ _).trans_le ((mul_le_of_le_one_left'
      ((O.valuation_le_one_iff _).2 (iffSubringMulMem.1 m j i))).trans (hj i))
  have e1 : H *ᵥ v = (κ⁻¹ * μ) • v := by rw [mul_smul, ← b, ← mulVec_mulVec, a, mulVec_smul, inv_smul_smul₀ padicAlgCl_21]
  have e2 : v = (κ⁻¹ * μ) • H' *ᵥ v := by rw [← mulVec_smul, ← e1, mulVec_mulVec, mul_eq_one_comm.1 i, one_mulVec]
  have k1Impl := k H h1
  rw [e1, Pi.smul_apply, smul_eq_mul, map_mul, mul_le_iff_le_one_left j0Impl] at k1Impl
  rw [← mul_inv_cancel_left₀ padicAlgCl_21 μ, map_mul, k1Impl.antisymm ((le_mul_iff_one_le_left j0Impl).1
    (((congrArg O.valuation (congrFun e2 j)).trans (map_mul _ _ _)).trans_le (mul_le_mul_right (k H' h2) _))), mul_one]
theorem appIdentity_4 (h : y ∈ D.X) {O : ValuationSubring ℂ} {G H H' : FlipCondition D.n ℂ} (h1 : H ∈ algebraMapLeMul _ O.toSubring) (h2 : H' ∈ algebraMapLeMul _ O.toSubring)
    (i : H * H' = 1) (e : G = H * evalGtIdentity D y a) (cm : Commute G (D.ofRealIdentity_2 y)) (a0 : a ≠ 0) (p1 : O.valuation a < 1) {v : MatrixMvPolynomialCondition D.n ℂ} {μ : ℂ}
    (b : G *ᵥ v = μ • v) : ComapIdentityIsGaloisCondition D y v := by
  have c : _ * _ * _ = _ := comapIdentity_5 (connectedComponentIn_subset _ _ h)
  have k : ∀ s κ w, subMemSubmodule a s = κ → κ ≠ 0 → homogeneousComponentEqBind D.L (comapIdentity y) *ᵥ w = s • w → G *ᵥ w = μ • w → w = 0 ∨ O.valuation μ = O.valuation κ :=
    fun s κ w u z p q => or_iff_not_imp_left.2 fun finsuppStrictBound => polynomialMvPolynomial_3 h1 h2 i finsuppStrictBound z (u ▸ addMulVecSubMulVecEq a p) (e ▸ q)
  have g : ∀ w, G *ᵥ w = μ • w → G *ᵥ homogeneousComponentEqBind D.L (comapIdentity y) *ᵥ w = μ • homogeneousComponentEqBind D.L (comapIdentity y) *ᵥ w := fun w q => by
    rw [mulVec_mulVec, (show Commute G (homogeneousComponentEqBind D.L (comapIdentity y)) from cm.smul_right I).eq, ← mulVec_mulVec, q, mulVec_smul]
  unfold ComapIdentityIsGaloisCondition
  generalize homogeneousComponentEqBind D.L (comapIdentity y) = T at c k g ⊢
  have h' : T *ᵥ T *ᵥ T *ᵥ v = T *ᵥ v := by rw [mulVec_mulVec, mulVec_mulVec, c]
  have e0 := k 0 _ (v - T *ᵥ T *ᵥ v) (isGaloisProdEq a).1 one_ne_zero (by rw [mulVec_sub, h', sub_self, zero_smul])
    (by rw [mulVec_sub, b, g _ (g _ b), smul_sub])
  have e1 := k 1 _ (T *ᵥ T *ᵥ v + T *ᵥ v) (isGaloisProdEq a).2.1 (inv_ne_zero a0) (by rw [mulVec_add, h', one_smul, add_comm])
    (by rw [mulVec_add, g _ (g _ b), g _ b, smul_add])
  have e2 := k (-1) _ (T *ᵥ T *ᵥ v - T *ᵥ v) (isGaloisProdEq a).2.2 a0 (by rw [mulVec_sub, h', neg_one_smul, neg_sub])
    (by rw [mulVec_sub, g _ (g _ b), g _ b, smul_sub])
  rw [map_one] at e0
  rw [map_inv₀] at e1
  have lt := (one_lt_inv₀ (O.valuation.pos_iff.2 a0)).2 p1
  rcases e0 with e0 | e0
  · rcases e1 with e1 | e1
    · exact ⟨-1, .inr (.inr rfl), by linear_combination (norm := module) e1 + e0⟩
    · replace e2 := e2.resolve_right fun e2 => (p1.trans lt).ne (e2.symm.trans e1)
      exact ⟨1, .inr (.inl rfl), by linear_combination (norm := module) (-1 : ℂ) • e0 + (-1 : ℂ) • e2⟩
  · replace e1 := e1.resolve_right fun e1 => lt.ne (e0.symm.trans e1)
    replace e2 := e2.resolve_right fun e2 => p1.ne (e2.symm.trans e0)
    exact ⟨0, .inl rfl, by linear_combination (norm := module) (2⁻¹ : ℂ) • e1 + (-2⁻¹ : ℂ) • e2⟩

end PureShimura.HeckeWronskians.PairwiseOfForallProdEqTheory
