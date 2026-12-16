import P.AbcPolynomialMethod.TowerConstants.LenAtom
import P.AbcPolynomialMethod.TowerConstants.FactorialBoundPowLePowRight
import P.AbcPolynomialMethod.AtomRules.RuleForAllData

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple.RuleSystem
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial AbcPolynomialMethod Arithmetic.E Arithmetic.E.ConstantHAbcStatementCondition
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6)
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

variable [CardNatAbsCondition] {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {e : ℝ}

theorem subgroupElimInl (hk : 1 ≤ k) {a : ℝ} (ha : a ≤ intermediateFieldInProof_2 k s) (x : CardZModCondition ι φ s k) (i : Fin s) (P : submoduleInProof_6 (IhCases (subgroupInProof ι κ φ s) (elimInProof_6 ι s (traceEnd ι n s k))))
    (hP : P.ForAllDataInProof (maxIdentitySubmodule_2 a)) : ((subgroupElim_4 κ n x i P).K (.inl ())).ForAllDataInProof (maxIdentitySubmodule_2 a) := by
  have h0 := LengthFilterLeOfFnEqMapTheory.valueNonneg_66 (s := s) hk
  have two : a ≤ 2 * intermediateFieldInProof_2 k s := by linarith
  refine (submoduleInProof_6.forAllData ..).2 ⟨trivial, fun w hw => ?_⟩
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hw
  obtain ⟨f₀, -, rfl⟩ := List.mem_map.1 hf
  refine ⟨⟨⟨hP, ?_⟩, ha⟩, ha.trans (le_add_of_nonneg_left (le_max_left _ _))⟩
  unfold singleIdentityLeD
  refine (submoduleInProof_6.forAllData ..).2 ⟨two, fun w hw => ?_⟩
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
  exact two

theorem subgroupElimForAllData (hk : 1 ≤ k) {a : ℝ} (ha : a ≤ intermediateFieldInProof_2 k s) (x : CardZModCondition ι φ s k) :
    ∀ j : ℕ, (subgroupElim_3 κ n x j).ForAllDataInProof (maxIdentitySubmodule_2 a)
  | 0 => ha
  | j + 1 => by
    rw [LengthFilterLeOfFnEqMapTheory.subgroupElimIdentity]
    split_ifs with h
    · exact ⟨subgroupElimForAllData hk ha x j, subgroupElimInl hk ha x ⟨j, h⟩ _ (subgroupElimForAllData hk ha x j)⟩
    · exact subgroupElimForAllData hk ha x j

theorem subgroupElim_5 (hk : 1 ≤ k) (he : 0 ≤ e) (completionIdentity : (2 * s + 8) * e ≤ intermediateFieldInProof_2 k s) (x : CardZModCondition ι φ s k) :
    RulesMaxIdentityCondition (subgroupElim_2 ι κ φ n s k x) (elimInProof_55 e) e := by
  intro r hr
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  have two : 2 * e ≤ intermediateFieldInProof_2 k s := le_trans (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) s]) he) completionIdentity
  obtain ⟨h₁, h₂⟩ := mulLeElim (ι := ι) (B := traceEnd ι n s k) he i
  have one : (1 : ℝ) ≤ CardNatAbsCondition.sz k := by exact_mod_cast (show 1 ≤ CardNatAbsCondition.sz k by have := CardNatAbsCondition.factorialBound k; omega)
  exact ⟨le_trans (by linarith) h₁, h₂.trans (le_trans (by linarith [LengthFilterLeOfFnEqMapTheory.oneBound_35 (s := s) hk]) one), two,
    subgroupElimInl hk two x i _ (subgroupElimForAllData hk two x i)⟩

theorem completionIdentityIntermediate_2 (span : C2Impl) (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k)
    (hn : 0 < n) (hnk : n ≤ k) (hL : toAffinePoint_2 ι κ φ n s k) {p : ℕ} [Fact p.Prime] {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {N : ℝ} {y' : elimInProof_6 ι s (traceEnd ι n s k) → subgroupInProof ι κ φ s → ℤ}
    {len : submoduleInProof_6 (IhCases (subgroupInProof ι κ φ s) (elimInProof_6 ι s (traceEnd ι n s k))) → submoduleInProof_6 (IhCases (subgroupInProof ι κ φ s) (elimInProof_6 ι s (traceEnd ι n s k))) → ℝ}
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c)) (hu : ∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k)
    (hp : CardNatAbsCondition.sz k < p) (hN : (CardNatAbsCondition.sz k : ℝ) ≤ N) (hPowBound_4 : N ^ 3 ≤ p) (hy : CoreCondition p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u))
    (he : 0 ≤ e) (completionIdentity : (2 * s + 8) * e ≤ intermediateFieldInProof_2 k s)
    (rbInProof : (8 * (k : ℝ) ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + 1 / intermediateFieldInProof_2 k s) ≤ CardNatAbsCondition.sz k)
    (bGt : PrimesSubNormFinrankData p (subgroupInProof_11 ι κ φ n s) N e (CardNatAbsCondition.sz k) y' len) {x : CardZModCondition ι φ s k}
    {dp : elimInProof_6 ι s (traceEnd ι n s k) → subgroupInProof ι κ φ s → ℝ} {dq : Fin s → φ → ℝ}
    (hdpImpl : ∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f) (hMatrixBound : FilterExpCondition_3 x dq)
    (hR : RulesSumCondition_3 (subgroupElim_2 ι κ φ n s k x) (elimInProof_55 e) len dp (2 * e) (1 / (CardNatAbsCondition.sz k : ℕ)))
    {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} (elimSym_2 : MaxSubgroupCondition x g τ γ) : NullSubfieldCondition n s k p z ρ u g τ γ := by
  intro F hF
  by_contra hNeInProof
  obtain ⟨i, hi, G, hG, hG0Impl⟩ := nullNeSubfield p _ τ γ _ _ s F hF hNeInProof
  have hk : 1 ≤ k := hn.trans_le hnk
  have inlInr : 0 < N := lt_of_lt_of_le (by exact_mod_cast (show 0 < CardNatAbsCondition.sz k by have := CardNatAbsCondition.factorialBound k; omega)) hN
  have three : 3 * e ≤ intermediateFieldInProof_2 k s :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) s]) he) completionIdentity
  let i' : Fin s := ⟨i, hi⟩
  have binaryPolynomialLam := hkOneLeCast depInProof_27 ltOfLtOfLeUnfold mvPolynomialCastRingHom sizedSupLeSupRight sizedSupLeSupRight_2 hcongSupIdentity ι κ φ n s k hι hκ hφ hn hnk hL z ρ u g τ γ x p N y' elimSym_2
    (fun c => (hρ c).1) hu hp hN hPowBound_4 hy i' (fun _ => G) (fun _ => hG)
  have logHeightLeFinrank : ev (PrimeFieldClosure p) (subgroupInProof_11 ι κ φ n s) (wittVector_2 p (PrimeFieldClosure p) (y' (.inr (.inl i'))))
      (∏ _a : Fin (maxInProof_6 k s (i' + 1) N), supIdentity (κ := κ) (φ := φ) (s := s) p n G) ≠ 0 := by
    rw [map_prod]
    simp only [subfieldWittVector p (y' (.inr (.inl i'))) z (fun m => hy (.inr (.inl i')) (.inl m)) G]
    rw [Finset.prod_const]
    exact pow_ne_zero _ hG0Impl
  obtain ⟨-, ok, short, -⟩ := AtomRulesTheory.filterInProof.ruleForAllData _ ((factorialBoundMulLeMul ι κ φ n s k hι hκ hφ hn hnk hL).2 x) _ le_rfl _
    (List.mem_map.2 ⟨i', List.mem_finRange i', rfl⟩)
  have low := bGt.lower (.inr (.inl i')) (subgroupInProof_10 κ i') _ (subgroupElim κ n x i') _ ⟨_, LengthFilterLeOfFnEqMapTheory.inrMembership_2 i'⟩
    (mulLeElim (ι := ι) (B := traceEnd ι n s k) he i').1 ok short logHeightLeFinrank fun R hR => binaryPolynomialLam R
      (rMemSubmoduleDep p _ (subgroupInProof_10 (ι := ι) (φ := φ) κ i') inlInr.le (three.trans (intermediateFieldBound_3 hL.pos _)) hR).1
      (rMemSubmoduleDep p _ (subgroupInProof_10 (ι := ι) (φ := φ) κ i') inlInr.le (three.trans (intermediateFieldBound_2 k s _)) hR).2
  exact low.not_gt (completionIdentityIntermediate span hL hk hn hρ hu hp inlInr hy he completionIdentity rbInProof bGt hdpImpl hMatrixBound hR i')

theorem leTransLtOfLtOfLe_3 (span : C2Impl) {Q : ℕ} (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hL : toAffinePoint_2 ι κ φ n s k) (he : 0 ≤ e)
    (completionIdentity : (2 * s + 8) * e ≤ intermediateFieldInProof_2 k s) (rbInProof : (8 * (k : ℝ) ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + 1 / intermediateFieldInProof_2 k s) ≤ CardNatAbsCondition.sz k)
    (hF : ∀ x : CardZModCondition ι φ s k, (subgroupElim_2 ι κ φ n s k x).ArithmeticBoundConditionCondition → (∀ l, (subgroupElim_2 ι κ φ n s k x).τ l ≤ 1) →
      RulesMaxIdentityCondition (subgroupElim_2 ι κ φ n s k x) (elimInProof_55 e) e → PrimeZMODConditionCondition_2 (subgroupElim_2 ι κ φ n s k x) (elimInProof_55 e) e Q Q) :
    PairwiseIsCoprimeCondition ι κ φ n s k ((Q + 1) * CardNatAbsCondition.sz k) ((Q + 1) * CardNatAbsCondition.sz k) := by
  intro J pl w g τ γ M hJImpl hτ hplImpl hM hMJ
  have hs := hL.le
  have hk1Impl : 1 ≤ k := le_trans hn hnk
  obtain ⟨hk, hwf⟩ := factorialBoundMulLeMul ι κ φ n s k hι hκ hφ hn hnk hL
  have hLeTransIdentity_20 : 1 ≤ CardNatAbsCondition.sz k := le_trans hk1Impl hk.le
  have hIdealEqBy : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos _) hLeTransIdentity_20) hJImpl
  obtain ⟨x, hA, hG, -⟩ := oneLePow_2 ι φ s k hι hφ hk1Impl hs g τ γ (fun j f => intLogHeight (w j f) / J) hτ
    (fun j hj => ⟨fun f => ⟨((hplImpl j hj).1 f).1, div_nonneg (Real.log_nonneg (le_max_left _ _)) hIdealEqBy.le, by
      rw [div_le_iff₀ hIdealEqBy]; linarith [((hplImpl j hj).1 f).2.2.2]⟩, (hplImpl j hj).2.2.1, (hplImpl j hj).2.2.2⟩)
  have hM' : intLogHeight M ≤ ((subgroupElim_2 ι κ φ n s k x).k : ℝ) * J :=
    hMJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) hIdealEqBy.le)
  have hJ0Impl : (Q : ℝ) ≤ J := by
    refine le_trans ?_ hJImpl
    exact_mod_cast (show Q ≤ (Q + 1) * CardNatAbsCondition.sz k from le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hLeTransIdentity_20))
  obtain ⟨q, hq, hMStrictBound, hq2Impl, hallImpl⟩ := hF x (hwf x) (constantSizeCUnfold ι κ φ n s k x hk1Impl) (subgroupElim_5 hk1Impl he completionIdentity x) J hJ0Impl M hM hM'
  refine ⟨q, hq, hMStrictBound, hq2Impl, ?_⟩
  intro y ex ρ hyeImpl hρ hQQ_2
  obtain ⟨p, hp, N, hHkillMvPolynomial, hkp, hkN, hPowBound_4, hThree⟩ := hallImpl _ _
    (hJInProof leTransMulNonneg ι κ φ n s k hι hκ hφ hn hnk hL Q J pl w g τ γ M q y ex ρ x hJImpl hτ
      (fun j hj => ⟨(hplImpl j hj).1, (hplImpl j hj).2.1⟩) hMStrictBound hyeImpl (fun i => (hρ i).1) hQQ_2 hA)
  refine ⟨p, hp, hHkillMvPolynomial, lt_trans hk hkp, ?_⟩
  intro z hz
  have hpq : ¬ (p : ℤ) ∣ q := fun h => hHkillMvPolynomial (Dvd.dvd.mul_right h M)
  obtain ⟨hrep, hdivImpl⟩ := arithmeticInProof_68 ι κ φ n s k pl w y ex ρ q p z hp.out hpq (fun i => (hρ i).2) hQQ_2 hz
  obtain ⟨len, bGt, rules⟩ := hThree _ hrep
  exact completionIdentityIntermediate_2 span hι hκ hφ hn hnk hL (fun c => ⟨(hρ c).1.1, hdivImpl c⟩)
    (fun j _ f => by rw [totalDegree_X]; exact hk1Impl) hkp hkN hPowBound_4 (fun _ _ => Int.ModEq.refl _) he completionIdentity rbInProof bGt
    (dq := fun i f => intLogHeight (w i f) / J) (fun _ _ => rfl) hG rules hA

end Arithmetic.ConstantTuple.RuleSystem

namespace Arithmetic.AbcPolynomialMethod
open ConstantTuple ConstantTuple.RuleSystem
open ConstantTuple.SizedImpl (powLeMax powBoundInProof_94)

theorem completionIdentityLeSize {k s : ℕ} (hk : 1 ≤ k) (hs : s ≤ k) : (2 * s + 8) * (1 / (arithmeticInProof_27 s k : ℝ)) ≤ intermediateFieldInProof_2 k s := by
  have q := powLeMax k
  have h₁ : (2 * s + 8) * 15 ≤ (2 * k + 2) ^ 2 * (2 * k + 2) ^ 4 := Nat.mul_le_mul (by nlinarith) (by omega)
  have h₂ : 4 * (k ^ 2 + k) ≤ (2 * k + 2) ^ 2 := by nlinarith
  have h₃ : (12 * k ^ 4) ^ (s - 1) ≤ ((2 * k + 2) ^ 4) ^ s :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
  have h : (2 * s + 8) * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤ arithmeticInProof_27 s k :=
    calc _ = (2 * s + 8) * 15 * (16 * k ^ 4) * (4 * (k ^ 2 + k)) * (12 * k ^ 4) ^ (s - 1) := by
          generalize (12 * k ^ 4) ^ (s - 1) = w
          ring
      _ ≤ (2 * k + 2) ^ 2 * (2 * k + 2) ^ 4 * (2 * k + 2) ^ 4 * (2 * k + 2) ^ 2 * ((2 * k + 2) ^ 4) ^ s :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ (by omega)) h₂) h₃
      _ = _ := by rw [arithmeticInProof_27, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add, add_comm _ (4 * s)]
  have pos : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) := by positivity
  rw [intermediateFieldEqPow k s hk, mul_one_div, div_le_div_iff₀ (Nat.cast_pos.2 (by unfold arithmeticInProof_27; positivity))
    (Nat.cast_pos.2 pos), one_mul]
  generalize 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) = w at h
  exact_mod_cast h

theorem numberFieldNonneg {k : ℕ} (hk : 1 ≤ k) (a s n : ℕ) :
    (8 * (k : ℝ) ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + 1 / intermediateFieldInProof_2 k s) ≤ RationalAbc.towerConstantsSize_2 a s n k := by
  have q := powLeMax k
  have hX := powBoundInProof_94 (s := s) hk le_rfl
  rw [intermediateFieldEqPow k s hk, one_div_one_div]
  generalize 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) = w at hX
  have h₁ : (2 * k + 2) ^ 4 ≤ (2 * k + 2) ^ (4 * s + 11) := Nat.pow_le_pow_right (by omega) (by omega)
  have h₂ : 4 * (2 * k + 2) ^ (4 * s + 11) ≤ (2 * k + 2) ^ (4 * s + 11 + 1) := by
    rw [pow_succ' _ (4 * s + 11)]
    exact Nat.mul_le_mul_right _ (by omega)
  have h₃ : 8 * k ^ 4 + 2 ≤ (2 * k + 2) ^ 4 := by omega
  have h₄ : 32 * k ^ 4 + 1 + w ≤ (2 * k + 2) ^ (4 * s + 11 + 1) := by
    generalize (2 * k + 2) ^ (4 * s + 11 + 1) = y at h₂
    generalize (2 * k + 2) ^ (4 * s + 11) = x at hX h₁ h₂
    omega
  have h₅ := Nat.mul_le_mul (Nat.pow_le_pow_left h₃ s) h₄
  rw [← pow_mul, ← pow_add] at h₅
  have h : (8 * k ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + w) ≤ RationalAbc.towerConstantsSize_2 a s n k :=
    h₅.trans (Nat.pow_le_pow_right (by omega) (le_trans (by omega) (Nat.le_add_left (10 * (s + 2)) _)))
  generalize RationalAbc.towerConstantsSize_2 a s n k = R at h
  exact_mod_cast h

theorem letILarge : AbcStatementRelativeInequalityAt := by
  intro hS F hF ι κ φ _ _ _ n s a k hι hκ hφ ha hak hn hnk hs
  letI := RationalAbc.factorialBoundPowLePowRight a s n
  have hk : 1 ≤ k := hn.trans_le hnk
  have largeImpl : toAffinePoint_2 ι κ φ n s k :=
    RationalAbc.powBoundLeRfl hι hκ hφ ha hak hn hnk hs (E := (4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2)) rfl
      le_rfl (min_le_left (WittCoordinateVanishing.arithmeticExplicitInequalities (Fintype.card ι) n (intermediateFieldInProof_7 k s)) (arithmeticConstantTuple_2 (Fintype.card ι) n (intermediateFieldInProof_7 k s)))
  have four : 4 ≤ arithmeticInProof_27 s k := le_trans (by omega) (Nat.le_self_pow (by omega) (2 * k + 2))
  refine leTransLtOfLtOfLe_3 (RationalAbc.primeMin a s n hS) (hι.trans hak) (hκ.trans hak) (hφ.trans hak) hn hnk largeImpl
    (by positivity) (completionIdentityLeSize hk hs) (numberFieldNonneg hk a s n)
    fun x wf hτ sp => hF _ _ ((2 * s + 3) * a) (arithmeticInProof_27 s k) wf hτ ?_ four sp
  show Fintype.card (subgroupInProof ι κ φ s) ≤ _
  exact RationalAbc.cardLeAdd_5 hι hκ hφ ha

end Arithmetic.AbcPolynomialMethod
