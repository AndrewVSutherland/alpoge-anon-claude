import P.PadicFrobeniusMethod.FrobeniusEigenvalues.SelGrp2
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.Eqv
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.Module
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.LagrangeCastSmulEqNsmul

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.hMap_11
open Matrix Polynomial
open L (MvPolynomialIsHomogeneousCondition)
open SubgroupZModCondition (subringInProof isAlgebraicIff MvPolynomialIsHomogeneousCondition_2)
open SpecialPointFrobenius (rtImpl finiteRangeSubset)
variable {p n : ℕ} {δ : FlipCondition n ℚ}
theorem aIdentity_88 {a : ℚ} (h : IsIntegral ℤ (a : ℂ)) : ∃ k : ℤ, (k : ℚ) = a :=
  IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algebraMap_iff (B := ℂ)).1 h)
theorem rangeIdentity_2 (a : ℂ) (h : ∀ σ : ℂ ≃+* ℂ, σ a = a) (i : IsIntegral ℤ a) : ∃ k : ℤ, a = k := by
  obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.1 (SpecialPointFrobenius.sumCongrDotProductSmulEq ⊥ fun σ _ => h σ)
  obtain ⟨k, rfl⟩ := aIdentity_88 i
  exact ⟨k, map_intCast _ _⟩
theorem aevalEqMatrix_5 (P : ℚ[X]) : aeval (matrixInProof_3.idealEqFinrank δ) (P.map (algebraMap ℚ ℂ)) = matrixInProof_3.idealEqFinrank (aeval δ P) :=
  (aeval_map_algebraMap _ _ _).trans (aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix δ P)
abbrev SubmoduleMatrixCondition (δ : FlipCondition n ℚ) := (finiteRangeSubset δ).toFinset
theorem matrixInProof_60 {b : ℂ} : b ∈ SubmoduleMatrixCondition δ ↔ b ∈ rtImpl δ := Set.Finite.mem_toFinset _
theorem mvPolynomialEqEval_4 {x : SubmoduleMatrixCondition δ → ℂ} (h : PureShimura.hMap_11.Eqv x) : ∃ P : ℚ[X], ∀ b : SubmoduleMatrixCondition δ, aeval b.1 P = x b := by
  classical
  obtain ⟨P, k⟩ := SpecialPointFrobenius.univGtPow (minpoly ℚ δ) (fun a => if m : a ∈ SubmoduleMatrixCondition δ then x ⟨a, m⟩ else 0) fun σ a m => by
    rw [dif_pos (matrixInProof_60.2 m), dif_pos (matrixInProof_60.2 (SpecialPointFrobenius.onePointSubfield_5 σ m))]; exact h σ _ _ rfl
  exact ⟨P, fun b => (k b (matrixInProof_60.1 b.2)).trans (dif_pos b.2)⟩
theorem detNePow (h : SpecialPointFrobenius.PosLinMonLinData 3 δ 1) : ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℚ V) (l : SubmoduleMatrixCondition δ → V), Function.Injective l ∧
    ∀ a b d : SubmoduleMatrixCondition δ, d.1 = a * b → l d = l a + l b := by
  obtain ⟨v, o⟩ := SpecialPointFrobenius.mvPolynomialMemR Nat.prime_three
  have k := fun b : SubmoduleMatrixCondition δ => SpecialPointFrobenius.SubgroupMatRangeMatData.isOpenMemTarget v o h (matrixInProof_60.1 b.2)
  haveI : IsMulTorsionFree (SpecialPointFrobenius.SubgroupMatRangeMatData.Γ v) := ⟨fun m m0 x y e => div_eq_one.1 (Subtype.ext (SpecialPointFrobenius.SubgroupMatRangeMatData.aevalMemSubmodule_2 v m0 _ (x / y).2
    (congrArg Subtype.val ((div_pow x y m).trans (div_eq_one.2 e)))))⟩
  let u : SubmoduleMatrixCondition δ → Additive (SpecialPointFrobenius.SubgroupMatRangeMatData.Γ v) := fun b => .ofMul ⟨.mk0 b fun e => by simpa [e] using SpecialPointFrobenius.SubgroupMatRangeMatData.valuationIff_5 v (k b), k b⟩
  exact ⟨_, _, inferInstance, fun b => DivisibleHull.coeAddMonoidHom _ (u b), fun a b e => Subtype.ext
    (congrArg (fun x => x.toMul.1.1) (DivisibleHull.coe_injective e)), fun a b d e =>
      (congrArg _ (show u d = u a + u b from congrArg Additive.ofMul (Subtype.ext (Units.ext e)))).trans (map_add _ _ _)⟩
def submonoidInProof_24 (δ : FlipCondition n ℚ) : Submonoid (FlipCondition n ℚ) := (⨅ b : SubmoduleMatrixCondition δ, (integralClosure ℤ ℂ).toSubmonoid.comap (aeval (R := ℚ) b.1)).map (aeval δ)
theorem aevalMembership {P : ℚ[X]} {F : ℕ} (h : ∀ b : SubmoduleMatrixCondition δ, IsIntegral ℤ (F * aeval b.1 P)) : (F : ℚ) • aeval δ P ∈ submonoidInProof_24 δ :=
  ⟨(F : ℚ) • P, Submonoid.mem_iInf.2 fun b => by
    rw [Submonoid.mem_comap, map_smul, Rat.smul_def, Rat.cast_natCast]; exact h b, map_smul _ _ _⟩
variable (s : (minpoly ℚ δ).Separable)
include s
theorem bindEqEval (P : ℂ[X]) (h : ∀ b ∈ SubmoduleMatrixCondition δ, P.eval b = 0) : aeval (matrixInProof_3.idealEqFinrank δ) P = 0 :=
  aeval_eq_zero_of_dvd_aeval_eq_zero (SpecialPointFrobenius.SubgroupMatRangeMatData.polynomialDvdP s fun b m => h b (matrixInProof_60.2 m)) (by
    rw [aevalEqMatrix_5, minpoly.aeval]; exact Matrix.map_zero _ Rat.cast_zero)
theorem mvPolynomialIdentity {x : SubmoduleMatrixCondition δ → ℂ} (h : PureShimura.hMap_11.Eqv x) (z : ∀ b, x b ≠ 0) {P : ℚ[X]} (k : ∀ b : SubmoduleMatrixCondition δ, aeval b.1 P = x b) :
    ∃ (u : (FlipCondition n ℚ)ˣ) (P' : ℚ[X]), u.1 = aeval δ P ∧ u⁻¹.1 = aeval δ P' ∧ ∀ b : SubmoduleMatrixCondition δ, aeval b.1 P' = (x b)⁻¹ := by
  obtain ⟨P', k'⟩ := mvPolynomialEqEval_4 (x := fun b => (x b)⁻¹) fun σ a b e => by rw [map_inv₀, h σ a b e]
  have : aeval δ P * aeval δ P' = 1 := by
    rw [← map_mul, ← map_one (aeval (R := ℚ) δ), ← sub_eq_zero, ← map_sub]
    refine Matrix.map_injective Rat.cast_injective (((aevalEqMatrix_5 _).symm.trans (bindEqEval s _ fun b m => ?_)).trans (Matrix.map_zero _ Rat.cast_zero).symm)
    rw [eval_map_algebraMap, map_sub, map_mul, k ⟨b, m⟩, k' ⟨b, m⟩, map_one, mul_inv_cancel₀ (z _), sub_self]
  exact ⟨⟨_, _, this, mul_eq_one_comm.1 this⟩, P', rfl, rfl, k'⟩
omit s
theorem small (n : ℕ) : ∃ c : ℕ, ∀ (p m B Q : ℕ) (δ : FlipCondition n ℚ), (minpoly ℚ δ).Separable → SpecialPointFrobenius.PosLinMonLinData 3 δ 1 → 0 < m → 0 < B → 2 ≤ Q →
    (∀ b ∈ SubmoduleMatrixCondition δ, ‖b‖ = 1 ∧ IsIntegral ℤ (m * b)) → (∀ (s : Finset ℕ) (x : ℕ → (FlipCondition n ℚ)ˣ) (F : ℕ → ℕ),
      (∀ i ∈ s, (∃ P, SpecialPointFrobenius.AevalCondition_10 (rtImpl δ) P ∧ (x i).1 = aeval δ P) ∧ (F i : ℚ) • (x i).1 ∈ submonoidInProof_24 δ ∧ (F i : ℚ) • (x i)⁻¹.1 ∈ submonoidInProof_24 δ) → B < s.card →
      ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ∀ q : primesSubringMonomial p, ¬ q.1.1 ∣ F i * F j → PosLinMonLinData q 1 (aLePow p ((x i)⁻¹ * x j)).1) →
    ∃ F Δ : ℕ, 0 < F ∧ F.Coprime Q ∧ F ≤ (Q * B * m) ^ c ∧ 0 < Δ ∧ Δ ≤ (Q * B * m) ^ c ∧
      ∀ q : primesSubringMonomial p, ¬ q.1.1 ∣ F → ∀ o ∈ submonoidInProof_24 δ, PosLinMonLinData q 1 ((Δ : expAevalIdentity p) • matrixInProof_10 p o) := by
  obtain ⟨c, evalEqZero_3⟩ := PureShimura.hMap_11.evalEqZero_3 rangeIdentity_2 n
  refine ⟨((2 * c + 3) * c * 2 + 1) * (n * n + 1), fun p m B Q δ s c3Impl m0 constantZeroImpl valuationSubringInProof_4 h cn => ?_⟩
  obtain ⟨V, _, _, l, l1, l2Impl⟩ := detNePow c3Impl
  have matrixInProof_11 : (SubmoduleMatrixCondition δ).card ≤ n := (Set.ncard_eq_toFinset_card _ _).symm.trans_le ((ncard_rootSet_le _ _).trans
    ((natDegree_le_of_dvd δ.minpoly_dvd_charpoly δ.charpoly_monic.ne_zero).trans_eq (δ.charpoly_natDegree_eq_dim.trans (Fintype.card_fin n))))
  have hR := fun (σ : ℂ ≃+* ℂ) b (m : b ∈ SubmoduleMatrixCondition δ) => matrixInProof_60.2 (SpecialPointFrobenius.onePointSubfield_5 σ (matrixInProof_60.1 m))
  obtain ⟨θ, F, f⟩ := evalEqZero_3 _ m V l matrixInProof_11 hR m0 h l1 l2Impl
  have z2Impl : ∀ i, 2 ≤ Q * (i + 1) := fun i => valuationSubringInProof_4.trans (Nat.le_mul_of_pos_right _ i.succ_pos)
  choose f1 f2 f3Impl f4 f5 pairIdentity_2 valueEqZero_24 using fun i => f _ (z2Impl i)
  choose P hP using fun i => mvPolynomialEqEval_4 (f4 i)
  choose x P' x1 x2Impl powBoundInProof_2 using fun i => mvPolynomialIdentity s (f4 i) (fun b => (pairIdentity_2 i b).1) (hP i)
  let r := fun i j => ∃ b b', b ≠ b' ∧ θ (Q * (i + 1)) b * θ (Q * (j + 1)) b' = θ (Q * (i + 1)) b' * θ (Q * (j + 1)) b
  obtain ⟨i, auxTerm, j, measurableGtMvPolynomial, finrankEqProd, k⟩ : ∃ i ∈ Finset.range (B * (2 * c + 1) + 1), ∃ j ∈ Finset.range (B * (2 * c + 1) + 1), ¬ r i j ∧
      ∀ q : primesSubringMonomial p, ¬ q.1.1 ∣ F (Q * (i + 1)) * F (Q * (j + 1)) → PosLinMonLinData q 1 (aLePow p ((x i)⁻¹ * x j)).1 := by_contra fun no => by
    have d : ∀ j, {i | r i j}.encard ≤ c := fun j => (valueEqZero_24 j).trans' (Set.encard_le_encard_of_injOn (f := fun i => Q * (i + 1))
      (fun i m => ⟨z2Impl i, m⟩) fun _ _ _ _ e => Nat.succ_injective (Nat.eq_of_mul_eq_mul_left (by omega) e))
    have := PureShimura.hMap_11.pEqZero (Finset.range (B * (2 * c + 1) + 1)) r (B := B) (fun t existsSubalgebraIsAlgebraic l =>
      let ⟨i, a, j, b, c, d⟩ := cn t x _ (fun i _ => ⟨⟨_, fun a m => ⟨(hP i ⟨a, matrixInProof_60.2 m⟩).trans_ne (pairIdentity_2 i _).1, fun b m' m'' =>
        (hP i ⟨_, matrixInProof_60.2 m''⟩).trans ((f5 i ⟨a, matrixInProof_60.2 m⟩ ⟨b, matrixInProof_60.2 m'⟩ _ rfl).trans (by rw [← hP, ← hP]))⟩, x1 i⟩,
        x1 i ▸ aevalMembership fun b => ((pairIdentity_2 i b).2 _ (.inl (hP i b))).1, x2Impl i ▸ aevalMembership fun b => ((pairIdentity_2 i b).2 _ (.inr (powBoundInProof_2 i b))).1⟩) l
      ⟨i, a, j, b, c, by_contra fun finrankEqProd => no ⟨i, existsSubalgebraIsAlgebraic a, j, existsSubalgebraIsAlgebraic b, finrankEqProd, d⟩⟩) fun j _ => ⟨(d j).trans' (Set.encard_le_encard fun _ m => m.2),
        (d j).trans' (Set.encard_le_encard fun _ ⟨_, b, b', a, e⟩ => ⟨b', b, a.symm, by rw [mul_comm, e, mul_comm]⟩)⟩
    rw [Finset.card_range] at this
    omega
  have logLeSubmodule : 2 ≤ Q * B * m := valuationSubringInProof_4.trans ((Nat.le_mul_of_pos_right _ constantZeroImpl).trans (Nat.le_mul_of_pos_right _ m0))
  have valuationLePow : ∀ i ∈ Finset.range (B * (2 * c + 1) + 1), (Q * (i + 1) * m) ^ c ≤ (Q * B * m) ^ ((2 * c + 3) * c) := fun i auxTerm => by
    rw [pow_mul, pow_succ]
    refine Nat.pow_le_pow_left (le_trans ?_ (Nat.mul_le_mul_right _ (Nat.lt_pow_self logLeSubmodule).le)) _
    rw [show (2 * c + 2) * (Q * B * m) = Q * (B * (2 * c + 1) + B) * m by ring]
    have := Finset.mem_range.1 auxTerm
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  generalize Q * B * m = Y at logLeSubmodule valuationLePow
  have hMap_4 : (1 : ℝ) ≤ Y := by exact_mod_cast one_le_two.trans logLeSubmodule
  have e : ∀ b : SubmoduleMatrixCondition δ, ((((F (Q * (i + 1)) * F (Q * (j + 1)) : ℕ) : ℚ) • (P' i * P j)).map (algebraMap ℚ ℂ)).eval b.1 =
      F (Q * (i + 1)) * (θ (Q * (i + 1)) b)⁻¹ * (F (Q * (j + 1)) * θ (Q * (j + 1)) b) := fun b => by
    rw [eval_map_algebraMap, map_smul, map_mul, powBoundInProof_2, hP, Rat.smul_def, Rat.cast_natCast, Nat.cast_mul, mul_mul_mul_comm]
  obtain ⟨Δ, d0, d1, d2⟩ := PureShimura.hMap_11.metricStrictBound hR rangeIdentity_2 (Z := Y ^ ((2 * c + 3) * c * 2)) (one_le_pow₀ hMap_4) matrixInProof_11 (bindEqEval s)
    (x := (((F (Q * (i + 1)) * F (Q * (j + 1)) : ℕ) : ℚ) • (P' i * P j)).map (algebraMap ℚ ℂ))
    (fun σ a b e => by simp only [eval_map_algebraMap]; rw [SpecialPointFrobenius.polynomialIdentity_3, e]) (fun a b k => by_contra fun ne => finrankEqProd ⟨a, b, ne, by
      have k := (e a).symm.trans (k.trans (e b))
      have := (pairIdentity_2 i a).1; have := (pairIdentity_2 i b).1; have := Nat.cast_ne_zero (R := ℂ).2 (f1 i).ne'; have := Nat.cast_ne_zero (R := ℂ).2 (f1 j).ne'
      field_simp at k
      linear_combination -k⟩) fun b m => by
      obtain ⟨a1, a2⟩ := (pairIdentity_2 i ⟨b, m⟩).2 _ (.inr rfl)
      obtain ⟨b1Impl, b2Impl⟩ := (pairIdentity_2 j ⟨b, m⟩).2 _ (.inl rfl)
      rw [e ⟨b, m⟩, norm_mul, pow_mul, pow_two]
      exact ⟨a1.mul b1Impl, mul_le_mul (a2.trans (by exact_mod_cast valuationLePow i auxTerm)) (b2Impl.trans (by exact_mod_cast valuationLePow j measurableGtMvPolynomial)) (norm_nonneg _) (by positivity)⟩
  refine ⟨_, Δ, mul_pos (f1 i) (f1 j), (f2 i).coprime_mul_right_right.mul_left (f2 j).coprime_mul_right_right,
    (Nat.mul_le_mul ((f3Impl i).trans (valuationLePow i auxTerm)) ((f3Impl j).trans (valuationLePow j measurableGtMvPolynomial))).trans ((pow_add _ _ _).symm.trans_le
      (Nat.pow_le_pow_right (by omega) (le_trans (by omega) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))))), d0, ?_, ?_⟩
  · refine (show Δ ≤ (2 * Y ^ ((2 * c + 3) * c * 2)) ^ (n * n) by exact_mod_cast d1).trans ?_
    rw [pow_mul _ (_ + 1), pow_succ' Y]
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ logLeSubmodule) _).trans (Nat.pow_le_pow_right (by positivity) (Nat.le_succ _))
  rintro q hq _ ⟨y, hy, rfl⟩
  obtain ⟨d, A, -, a, b⟩ := finitePlaceEqAlgebraMap {q} one_pos (α := ((x i)⁻¹ * x j).1) (by rintro _ rfl; rw [Nat.cast_one, norm_one]; exact k _ hq)
  rw [Nat.cast_one, one_smul, Units.val_mul, x1, x2Impl, ← map_mul] at b
  have := d2 d (y.map (algebraMap ℚ ℂ)) (fun u v => by
    have := congrArg (fun z : ℚ => (z : ℂ)) (congrFun₂ b u v)
    simp only [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_natCast, isAlgebraicIff, Matrix.map_apply, Rat.cast_intCast] at this
    rw [aevalEqMatrix_5, map_smul, matrixInProof_3.idealEqFinrank, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, mul_left_comm, this, Rat.cast_natCast]
    exact (isIntegral_natCast _).mul (isIntegral_intCast _)) fun b m => eval_map_algebraMap y b ▸ Submonoid.mem_iInf.1 hy ⟨b, m⟩
  choose Z hZImpl using fun u v => aIdentity_88 (a := Δ * ((d ^ (SubmoduleMatrixCondition δ).card : ℕ) * aeval δ y u v)) (by
    convert this u v using 1
    rw [aevalEqMatrix_5, matrixInProof_3.idealEqFinrank, Matrix.map_apply]; push_cast; ring)
  exact matrixInProof_327 (fun k => a q rfl (q.1.2.dvd_of_dvd_pow k)) ⟨.of Z, Matrix.ext hZImpl⟩
theorem hcmImpl {η : FlipCondition n (expAevalIdentity p)} {f : ℕ} (s : (minpoly ℚ δ).Separable) (c3Impl : SpecialPointFrobenius.PosLinMonLinData 3 δ 1) (pairIdentity : 0 < f) (h : Commute η (matrixInProof_10 p δ ^ f))
    {x : FlipCondition n ℚ} (m : x ∈ Algebra.adjoin ℚ {δ}) : Commute η (matrixInProof_10 p x) := by
  have k : Commute η (matrixInProof_10 p δ) := Matrix.ext fun a b => funext fun q => by
    let Q : MvPolynomial (Fin n × Fin n) ℚ_[q.1.1] := ∑ k, (.C (η a k q) * .X (k, b) - .X (a, k) * .C (η k b q))
    have : ∀ y : FlipCondition n ℚ, MvPolynomial.eval (fun i => (y i.1 i.2 : ℚ_[q.1.1])) Q = 0 ↔ (η * matrixInProof_10 p y) a b q = (matrixInProof_10 p y * η) a b q := fun y => by
      simp [Q, mul_apply, matrixInProof_10, sub_eq_zero]
    exact (this _).1 (pow_one δ ▸ SpecialPointFrobenius.SubgroupMatRangeMatData.isGaloisLeFinrank n f δ _ Q pairIdentity s c3Impl (fun j => (this _).2 (by
      rw [matrixIdentity_103, pow_mul, (h.pow_right j).eq])) 1)
  induction m using Algebra.adjoin_induction with
  | mem x m => exact m ▸ k
  | algebraMap r => exact (show matrixInProof_10 p (algebraMap _ _ r) = algebraMap _ _ (subringMonomial p r) from diagonal_map (map_zero (subringMonomial p))) ▸
      (Algebra.commutes _ _).symm
  | add x y _ _ a b => rw [matrixEqSubringMonomial, map_add]; exact a.add_right b
  | mul x y _ _ a b => exact matrixIdentity_17 x y ▸ a.mul_right b
theorem selRed (logLeFinrank : SubgroupTopCondition_2 fun e c => addSubgroupLam e c) (red : SubmoduleIsHomogeneousCondition) (withLpEqStar : SubsemiringDepCoprimeCondition) (aut : SpecialPointFrobenius.DetMatrixCondition_2) : SubringRelativeInequalityAtCondition_2 := fun r₀ c₁ tendstoGtAtTop _ D C g₀ selImpl => by
  obtain ⟨c2, -, red⟩ := red D C g₀ selImpl
  obtain ⟨c3Impl, -, withLpEqStar⟩ := withLpEqStar D C g₀ selImpl
  obtain ⟨ofNatCond, -, logLeFinrank⟩ := logLeFinrank D C g₀ selImpl
  obtain ⟨ofNatCond_2, smImpl⟩ := small D.n
  refine ⟨c2 + c3Impl + ofNatCond + 3 + c₁ + (1 + ofNatCond + c₁) * (ofNatCond_2 + (ofNatCond_2 + 1) * ofNatCond_2), by omega, fun p hp e eg hc P b γ u E f x W 𝔱 δ₀ δ bs mk lieSubalgebraLieSpan prodEqZero => ?_⟩
  have h3 : 3 < p := by omega
  replace withLpEqStar := (withLpEqStar p e eg (by omega)).2
  replace logLeFinrank := logLeFinrank p e eg (by omega)
  obtain ⟨pairIdentity, -, hδ, hSubmoduleZModArrGt, ⟨N, -, hSmulVecMul⟩, ⟨-, -, A, -, dA, -⟩, nonunitsCondition_3, fr⟩ := prodEqZero.frob
  have expLeNorm : ∀ M, 0 < M → M.Coprime p → subringInProof p (3 * M) := fun M a b => ⟨by omega, dvd_mul_right _ _, (K.c3Impl h3).mul_left b⟩
  obtain ⟨w, lw⟩ := K.mvPolynomialIffHyperfilter hp.out (fun M => matrixInProof_10 p (isAlgebraicIff (W (3 * M)).1)) fun M M' a b c => expSymIffCastRingHom hp.out fun i j => (Int.natCast_dvd_natCast.2
    (dvd_mul_left M 3)).trans ((prodEqZero.zModIdentity _ (expLeNorm M (Nat.pos_of_dvd_of_pos c a) (b.coprime_dvd_left c))).2 _ (expLeNorm M' a b) (mul_dvd_mul_left 3 c) i j)
  have wK := K.kMemExistsSingle h3 fun M a b => ⟨_, (prodEqZero.zModIdentity _ (expLeNorm M a b)).1, lw M a b⟩
  replace lw : ∀ M, subringInProof p M → SubfieldCoprimeCondition M (matrixInProof_10 p (isAlgebraicIff (W M).1)) w := fun M l => normIff_2.2 fun q =>
    (normIff_2.1 (expSymIffCastRingHom hp.out ((prodEqZero.zModIdentity M l).2 _ (expLeNorm M l.1 l.2.2) (dvd_mul_left _ _))) q).trans (normIff_2.1 (lw M l.1 l.2.2) q)
  obtain ⟨⟨w, rfl⟩, subringInProof_25⟩ := (withLpEqStar _ wK.1).1
  obtain ⟨γ, rfl⟩ := (withLpEqStar _ bs.2.2.2.1.1).1.1
  have mulIdentity_9 := coeUnitsInvGrp wK
  have c3Impl : SpecialPointFrobenius.PosLinMonLinData 3 δ 1 := by
    obtain ⟨d, B, a, k⟩ := prodEqZero.one 0
    obtain ⟨-, -, w1Impl, w2Impl, -⟩ := C.wf _ _ _ _ mk
    simp only [zero_add, pow_one] at k
    choose Z hZImpl using fun i j => dvd_sub (w1Impl i j) (w2Impl 3 _ (by omega) (dvd_mul_right 3 r₀) i j)
    generalize u (3 * r₀) = v at *
    generalize W (3 * r₀) = V at *
    have z : v - 1 = (3 : ℤ) • of Z := Matrix.ext fun i j => (by simp : _ = _).trans (hZImpl i j)
    refine ⟨d, V⁻¹.1 * ((r₀ : ℤ) • B + (d : ℤ) • ((∑ i ∈ Finset.range c₁, v ^ i) * of Z * V.1)), a.coprime_mul_right_right, ?_⟩
    rw [eq_add_of_sub_eq (geom_sum_mul v c₁).symm, z, mul_smul_comm, add_mul, one_mul, smul_mul_assoc] at k
    generalize (∑ i ∈ Finset.range c₁, v ^ i) * of Z * V.1 = Y at k
    rw [mulIdentity_7, ← mul_smul_comm]
    refine ((evalGtIdentity (Int.castRingHom ℚ) V).inv_mul_cancel_left _).symm.trans (congrArg (isAlgebraicIff V⁻¹.1 * ·) (show isAlgebraicIff V.1 * _ = _ from ?_))
    rw [mul_smul_comm, mul_sub, mul_one]
    generalize isAlgebraicIff V.1 * δ = T at k
    ext i j
    have := congrFun₂ k i j
    simp only [isAlgebraicIff, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply, smul_eq_mul] at this ⊢
    push_cast at this ⊢
    linear_combination this
  obtain ⟨-, s, n1, mp⟩ := aut D x prodEqZero.tor.1.1 δ hδ.1 hSmulVecMul.2.1 (matIdentity prodEqZero.tor.1.2.2 hSubmoduleZModArrGt)
  have fr : w.1 * matrixInProof_10 p δ ^ f = γ.1 ^ (c₁ * f) * w.1 := aEqB_6 hp.out h3 fun M l => normIff_2.2 fun q => by
    have i := matrixInProof_327 (q := q) (N := 1) (fun k => q.2 ((Nat.prime_dvd_prime_iff_eq q.1.2 hp.out).1 (q.1.2.dvd_of_dvd_pow k)))
      ⟨A, by rwa [Nat.cast_one, one_smul]⟩
    have k := normIff_2.1 (matrixInProof_124 hp.out (fr M l)) q
    rw [matrixIdentity_17, mulIdentity_7, matrixIdentity_17, powIdentity_76, matrixIdentity_103, matrixIdentity_103] at k
    rw [Nat.cast_one, one_smul, matrixIdentity_103] at i
    have a := normIff_2.1 (lw M l) q
    exact ((a.symm.coeffMemW (haPowZero (norm_nonneg _)) (norm_nonneg _) (iffDualNumberOnePos.1 mulIdentity_9 q).1 i).trans k).trans (((normIff_2.1 (lieSubalgebraLieSpan M l.1 l.2.2) q).computableGtPow
      (norm_nonneg _) (matrixInProof_126 _) lieSubalgebraLieSpan.int _).coeffMemW a (norm_nonneg _) ((matrixInProof_126 _).pow _) (iffDualNumberOnePos.1 mulIdentity_9 q).1)
  have cm : ∀ y : (FlipCondition D.n ℚ)ˣ, y.1 ∈ Algebra.adjoin ℚ {δ} → ∀ η, η = 1 ∨ ZsImpl e γ 1 η → Commute (w⁻¹ * η * w) (aLePow p y) := fun y m η c =>
    Units.ext (hcmImpl s c3Impl pairIdentity (by
      rw [← w.inv_mul_cancel_left (_ ^ f), fr, ← mul_assoc]
      exact Commute.units_val (((c.elim (· ▸ .one_left _) (·.2.1)).pow_right (c₁ * f)).map (MulAut.conj w⁻¹))) m)
  have polynomialMvPolynomial : (1 : U D.n p).1 ∈ subgroupZMod D p ∧ KillingFormToSubmoduleCondition P (P.existsDetNatAbs (1 : U D.n p).1) ∧ Commute γ 1 := by
    obtain ⟨-, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -⟩ := bs
    exact ⟨K.kMemSubgroupZMod K.powZeroTransLeMem, (pIdentity_4 (P := P)).symm ▸ ((red p e eg (by omega)).1 P ok).1, .one_right _⟩
  have finrankEqSubmodule : ∀ {i j}, i ≤ j → p ^ i ≤ p ^ j := Nat.pow_le_pow_right hp.out.pos
  refine ⟨fun _ => ⟨δ, Algebra.self_mem_adjoin_singleton _ _, Algebra.self_mem_adjoin_singleton _ _, hδ, ?_, p ^ c₁, finrankEqSubmodule (by omega),
    pow_pos hp.out.pos _, Nat.cast_pow (α := ℚ) p c₁ ▸ nonunitsCondition_3⟩, fun N₁ g lv hg dg inlInrSubmodule => (Set.encard_le_encard ?_).trans
    ((fixedFieldMemIcc logLeFinrank subringInProof_25 mulIdentity_9 bs polynomialMvPolynomial (mulIdentity_9.pow 0) lieSubalgebraLieSpan lw (· ∈ Algebra.adjoin ℚ {δ}) (fun y _ => cm y) lv hg (Commute.one_right _) dg inlInrSubmodule).trans
      (Nat.cast_le.2 (by rw [one_mul]; exact finrankEqSubmodule (by omega))))⟩
  swap
  · exact fun _ ⟨s, a, d, b, c⟩ => ⟨s, d, b, a, c⟩
  have iR : ∀ b ∈ SubmoduleMatrixCondition δ, ‖b‖ = 1 ∧ IsIntegral ℤ ((p ^ c₁ : ℕ) * b) := fun b m => ⟨n1 b (matrixInProof_60.1 m), by
    have := SpecialPointFrobenius.isIntegralCard (P := (p : ℚ) ^ c₁ • X) (matrixInProof_60.1 m) (by rwa [map_smul, aeval_X])
    rwa [map_smul, aeval_X, Rat.smul_def, Rat.cast_pow, Rat.cast_natCast, ← Nat.cast_pow] at this⟩
  obtain ⟨N₁, n0, hN⟩ := SpecialPointFrobenius.den s
  replace smImpl := fun Q valuationSubringInProof_4 => smImpl p _ ((1 * p) ^ ofNatCond) Q δ s c3Impl (pow_pos hp.out.pos c₁) (by positivity) valuationSubringInProof_4 iR fun t y F a l => by
    obtain ⟨i, auxTerm, j, measurableGtMvPolynomial, ne, k⟩ := existsMulAutConj logLeFinrank subringInProof_25 mulIdentity_9 (g := w) (N₁ := N₁) ⟨⟨b, bs⟩, polynomialMvPolynomial, subringInProof_25, ((aEqZero_5 (α := 1) (rightNeZeroOfMulDet (K.mulOneMatrix n0))).mul mulIdentity_9).subringLinearMap
      (by rw [map_one, one_mul]), fun q => (iffDualNumberOnePos.1 ((mulIdentity_9.fderivIdentity.mul (coeUnitsInvGrp bs.2.2.2.1)).mul mulIdentity_9) q).1, (mulIdentity_9.fderivIdentity.mul mulIdentity_9).subringLinearMap (by rw [mul_one])⟩ (submonoidInProof_24 δ)
      (by rintro _ ⟨y, hy, rfl⟩; exact (hN y fun b m => Submonoid.mem_iInf.1 hy ⟨b, matrixInProof_60.2 m⟩).imp fun _ => Eq.symm) t y F (fun i m =>
        let ⟨⟨P, a, b⟩, c⟩ := a i m; ⟨b ▸ (mp P a).1.2.2.1, cm _ (b ▸ aeval_mem_adjoin_singleton _ _), c⟩) l
    exact ⟨i, auxTerm, j, measurableGtMvPolynomial, ne, fun q a => (by group : w⁻¹ * (w * aLePow p ((y i)⁻¹ * y j) * w⁻¹) * w = aLePow p ((y i)⁻¹ * y j)) ▸ (k q a).1⟩
  obtain ⟨F, Δ, a1, -, a2, a3, a4Impl, ackBound_2⟩ := smImpl p (by omega)
  obtain ⟨F', Δ', -, b1Impl, -, b3Impl, b4Impl, pointSubmoduleLePow⟩ := smImpl (p * F) (by nlinarith)
  have k : ∀ o ∈ submonoidInProof_24 δ, ∃ j, ∀ i, ∃ A, isAlgebraicIff A = ((Δ * Δ' * p ^ (j + i) : ℕ) : ℚ) • o := fun o m => by
    obtain ⟨j, A, k⟩ := eqvInProof_5 (p := p) (α := ((Δ * Δ' : ℕ) : ℚ) • o) (β := 0) one_pos (by
      rw [matrixEqSubringMonomial 0, map_zero, matrixIdentity_83, Nat.cast_mul]
      refine iffMatrixMatrix.2 fun q => ?_
      by_cases c : q.1.1 ∣ F
      · rw [mul_smul]
        exact ((sMODIffPow a3).2 (pointSubmoduleLePow q (fun c' => q.1.2.not_dvd_one (b1Impl.gcd_eq_one ▸ Nat.dvd_gcd c' (c.mul_left p))) o m)).mono
          ((mul_one _).trans_le (normLeHouse q _))
      · rw [mul_comm, mul_smul]
        exact ((sMODIffPow b3Impl).2 (ackBound_2 q c o m)).mono ((mul_one _).trans_le (normLeHouse q _)))
    rw [sub_zero, Nat.cast_one, one_smul] at k
    exact ⟨j, fun i => ⟨_, (matrixMapInjectiveEq (p ^ i) A).trans (by rw [← k, smul_smul, smul_smul]; congr 1; push_cast; ring)⟩⟩
  obtain ⟨y, P', y1Impl, y2, hRLeY⟩ := mvPolynomialIdentity s (x := (·.1)) (P := X) (fun _ _ _ => id)
    (fun b => norm_ne_zero_iff.1 ((iR b b.2).1 ▸ one_ne_zero)) fun _ => aeval_X _
  obtain ⟨j, k1Impl⟩ := k _ (aevalMembership (P := X) fun b => (aeval_X (R := ℚ) b.1).symm ▸ (iR b b.2).2)
  obtain ⟨j', k2Impl⟩ := k _ (aevalMembership (P := P') fun b => by
    rw [hRLeY, Complex.inv_eq_conj (iR b b.2).1]; exact (iR _ (matrixInProof_60.2 (SpecialPointFrobenius.onePointSubfield_5 starRingAut (matrixInProof_60.1 b.2)))).2)
  obtain ⟨A, k1Impl⟩ := k1Impl j'
  obtain ⟨B, k2Impl⟩ := k2Impl j
  rw [← y2, coe_units_inv, y1Impl, add_comm] at k2Impl
  rw [aeval_X, smul_smul, ← Nat.cast_mul, mul_assoc, ← pow_add] at k1Impl k2Impl
  refine ⟨Δ * Δ', ?_, _, by positivity, hSmulVecMul.2.1, A, B, k1Impl, k2Impl⟩
  rw [show p * F * (1 * p) ^ ofNatCond * p ^ c₁ = F * p ^ (1 + ofNatCond + c₁) by ring] at b4Impl
  rw [show p * (1 * p) ^ ofNatCond * p ^ c₁ = p ^ (1 + ofNatCond + c₁) by ring] at a2 a4Impl
  refine (Nat.mul_le_mul a4Impl (b4Impl.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ a2) _))).trans ?_
  rw [← pow_succ, ← pow_mul _ (ofNatCond_2 + 1), ← pow_add, ← pow_mul]
  exact finrankEqSubmodule (by omega)
variable (fractionRingAlgebraMap : SiegelModularVarieties.SubmoduleIsHomogeneousCondition) (l2Impl : SiegelModularVarieties.TendstoFilterCondition) (s3Impl : SiegelModularVarieties.NumberFieldIndepConditionCondition) (cardGt : SiegelModularVarieties.NumberFieldFinrankCondition_7) (grp : AddSubgroupMatrixCondition) (red : SubmoduleIsHomogeneousCondition) (rat : MvPolynomialAnalyticOnNhdCondition) (elimBound : SubringCountableCondition) (logPos_2 : SubringCardCondition) (withLpEqStar : SubsemiringDepCoprimeCondition)
include fractionRingAlgebraMap l2Impl s3Impl cardGt grp red rat elimBound logPos_2 withLpEqStar
theorem selGrpGrp (evalEqSum : CoreConditionSpanInsertCondition) (vIdentity_7 : CharZeroCastCondition) : SubringRelativeInequalityAtCondition :=
  selGrp_7 (logLeFinrank grp red rat logPos_2 (selGrp_2 grp red rat elimBound) (genusImpl fractionRingAlgebraMap l2Impl s3Impl cardGt)) grp red withLpEqStar evalEqSum (vIdentityToLin vIdentity_7)
theorem selRedGrp (aut : SpecialPointFrobenius.DetMatrixCondition_2) : SubringRelativeInequalityAtCondition_2 := selRed (logLeFinrank grp red rat logPos_2 (selGrp_2 grp red rat elimBound) (genusImpl fractionRingAlgebraMap l2Impl s3Impl cardGt)) red withLpEqStar aut

end PureShimura.PadicFrobenius.hMap_11
