import P.AbcPolynomialMethod.AllDegreesAbc.ArithmeticAllDegreesFormCondition2
import P.AbcPolynomialMethod.AllDegreesAbc.HzeroZMODHkill
import P.AbcPolynomialMethod.NullSpaceVanishing.IteratedPreimage

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial ConstantTuple ConstantTuple.ContainsSpecialLinearNumberField
open Arithmetic.E.ConstantHAbcStatementCondition (ArithmeticCarrier aevalIff_5 inrInProof mvPolynomialSupport zilberPinkHeightsIdentity traceEqMul inlSubgroup inrAevalIff_2 inlInr_3 supportMonomial_2 aevalIdentityInl_3 PrimeSubmoduleCondition PrimeRestrictSupportCondition arithmeticInProof_15 arithmeticInProof_29 inrInl_9 nullBound)

section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ}

private theorem pMemDep_4 {ω ω₁ ω₂ : L → ℝ} {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ l, ω l ≤ x * ω₁ l + y * ω₂ l) {P : idealMvPowerSeries K dep} (h₁ : P ∈ submoduleDep p dep K ω₁ a) (h₂ : P ∈ submoduleDep p dep K ω₂ b) :
    P ∈ submoduleDep p dep K ω (x * a + y * b) := depIffSupport.2 fun m hm => by
  have e : ∀ m : ProjectiveVarietiesCondition dep, asIdealEqP p (fun l => x * ω₁ l + y * ω₂ l) m = x * asIdealEqP p ω₁ m + y * asIdealEqP p ω₂ m := fun m => by
    induction m using Finsupp.induction_linear with
    | zero => simp [asIdealEqP]
    | add a b ha hb => rw [mLeAdd, mLeAdd, mLeAdd, ha, hb]; ring
    | single v c => simp only [asIdealEqP, Finsupp.weight_single, nsmul_eq_mul]; ring
  refine (supportIdentitySumLeSumLe h m).trans ((e m).le.trans (add_le_add ?_ ?_))
  · exact mul_le_mul_of_nonneg_left (depIffSupport.1 h₁ m hm) hx
  · exact mul_le_mul_of_nonneg_left (depIffSupport.1 h₂ m hm) hy

private theorem depMembership_15 {ω : L → ℝ} {x : ℝ} (hx : 0 ≤ x) : (1 : idealMvPowerSeries K dep) ∈ submoduleDep p dep K ω x := by
  refine depBound_3 hx ?_
  simpa using powMemDep (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
end Degrees

private theorem powBoundInProof_390 {n k : ℕ} (hk : 1 ≤ k) {γ : ℕ → ℝ} {j : ℕ} (h : γ j ≤ (k : ℝ) ^ 2 / 4) :
    arithmeticInProof_15 n k γ j + ((n + 1) * k ^ 2 * k + n * k) ≤ arithmeticInProof_29 n k := by
  have h1 : ⌈(mvPolynomialSupport n k : ℝ) * γ j⌉₊ ≤ (n + 1) * k ^ 4 := Nat.ceil_le.2 (by
    refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans (le_of_eq ?_)
    rw [mvPolynomialSupport]
    push_cast
    ring)
  have finrankEqSubmodule : ∀ a ≤ 5, (n + 1) * k ^ a ≤ (n + 1) * k ^ 5 := fun a ha =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
  have h2 := finrankEqSubmodule 4 (by norm_num)
  have h3 := finrankEqSubmodule 3 (by norm_num)
  have h4 := finrankEqSubmodule 1 (by norm_num)
  have e : arithmeticInProof_29 n k = 12 * ((n + 1) * k ^ 5) := by rw [arithmeticInProof_29, mvPolynomialSupport]; ring
  have e3Impl : (n + 1) * k ^ 2 * k = (n + 1) * k ^ 3 := by ring
  have e1 : (n + 1) * k ^ 1 = n * k + k := by ring
  rw [arithmeticInProof_15, e, e3Impl]
  omega

theorem powNeZeroCastNeZero : ArithmeticAllDegreesFormCondition_52 := by
  intro hH hΦ hR hP hB hN ι κ _ _ n s k hn ofNatCond _ τ γ u g p _ ρ E hτ hγ hρ
  have hk : 1 ≤ k := by omega
  have hp : ((p : ℝ) ^ (n - 1)) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  obtain ⟨hFlag, cardInProof_147, oneLeMulOfOneLeOfOneLe_2⟩ := hN ι n s k τ γ g hn ofNatCond hτ hγ
  have law := hH ι Unit n s k hn τ p (ResidueGeometry.PrimeFieldClosure p)
  have phi := hΦ ι Unit n s k hn τ p (ResidueGeometry.PrimeFieldClosure p)
  have rel := hR ι κ n s k hn ofNatCond τ u p ρ E hτ hρ
  have mvPolynomialIffValuation := hP ι κ n s k hn ofNatCond τ u g p ρ E hτ
  have finsuppSingle_6 := fun j : Fin s => hB ι κ n s k hn hk τ u p ρ E j
  have hSubmoduleDistinct_2 : 4 * (arithmeticInProof_29 n k : ℝ) + 2 * k ≤ traceEqMul k := by exact_mod_cast oneLeMulOfOneLeOfOneLe_2
  have mvPolynomialInProof : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have subalgebraInProof_4 : (0 : ℝ) ≤ arithmeticInProof_29 n k := Nat.cast_nonneg _
  generalize aevalIdentityInl_3 (s := s) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) n k τ = Φ at phi rel mvPolynomialIffValuation ⊢
  have mul : ∀ {a b : ℕ} {F G : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ArithmeticCarrier ι Unit s => n}, F ∈ submoduleDep p _ _ (inlInr_3 n k τ) a →
      G ∈ submoduleDep p _ _ (inlInr_3 n k τ) b → supportMonomial_2 p _ n k hn τ (a + b) (F * G) = supportMonomial_2 p _ n k hn τ a F * supportMonomial_2 p _ n k hn τ b G := by
    intro a b F G hF hG
    rw [supportMonomial_2, mul_add]
    exact (law _ _ F G).1 (((law 0 0 F F).2.2.2.2.2.2.2.1 a).1 hF) (((law 0 0 G G).2.2.2.2.2.2.2.1 b).1 hG)
  have dg : ∀ (a : ℕ) {d : ℝ} {F : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ArithmeticCarrier ι Unit s => n}, F ∈ submoduleDep p _ _ 1 d →
      supportMonomial_2 p _ n k hn τ a F ∈ submoduleDep p _ _ 1 (d + a) := by
    intro a d F hF
    have := (law (p ^ (n - 1) * a) 0 F F).2.2.2.2.2.1 d hF
    rwa [Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _ hp] at this
  have cof : ∀ A ∈ submoduleDep p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) 1 k,
      Φ A ∈ submoduleDep p _ _ (inlInr_3 n k τ) ((n + 1) * k ^ 2 * k + n * k : ℕ) ∧ Φ A ∈ submoduleDep p _ _ 1 (n * k) := fun A hA => by
    have h2 := (phi A).2.2.1 _ _ hA (pMemDep_4 (x := ((n + 1) * k ^ 2 : ℕ)) (Nat.cast_nonneg _) le_rfl
      (fun l => by rw [Pi.one_apply, mul_one, zero_mul, add_zero]; exact Nat.cast_le.2 (hFlag l).2) hA hA)
    refine ⟨depBound_3 ?_ h2.1, h2.2⟩
    push_cast
    linarith
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi P hSumMemRange
  obtain ⟨d1, d2, d3⟩ := cardInProof_147 i hi
  have hDistGtInl : (n : ℝ) * k + arithmeticInProof_15 n k γ i ≤ arithmeticInProof_29 n k := by exact_mod_cast d2
  have wt : Φ P ∈ submoduleDep p _ _ (inlInr_3 n k τ) (arithmeticInProof_15 n k γ i) := by
    refine depBound_3 ?_ ((phi P).2.2.1 _ _ hSumMemRange.1.1 (pMemDep_4 (Nat.cast_nonneg (mvPolynomialSupport n k)) zero_le_one
      (fun l => by rw [Pi.one_apply, mul_one]; exact (hFlag l).1) hSumMemRange.1.2 hSumMemRange.1.1)).1
    linarith
  have derivationSubmodule := depBound_3 hDistGtInl (dg (arithmeticInProof_15 n k γ i) (cof P hSumMemRange.1.1).2)
  refine ⟨wt, ?_⟩
  rw [nullIdentity]
  refine Submodule.mem_sup_right ⟨⟨depBound_3 (by linarith) derivationSubmodule, ?_⟩, (Submodule.mem_iInf _).2 fun f => ?_⟩
  · have h2 : supportMonomial_2 p _ n k hn τ (arithmeticInProof_15 n k γ i) (Φ P) ∈ submoduleDep p _ _ (inlInr_3 n k τ) (arithmeticInProof_15 n k γ i) :=
      ((law 0 0 _ 0).2.2.2.2.2.2.2.1 _).2 fun a ha => le_of_eq
        ((law _ 0 (Φ P) 0).2.2.2.2.1 (((law 0 0 _ 0).2.2.2.2.2.2.2.1 _).1 wt) ha)
    have h3 := (law (p ^ (n - 1) * arithmeticInProof_15 n k γ i) 0 (Φ P) 0).2.2.2.2.2.2.1 0 (phi P).2.1
    have t0 : 0 ≤ Arithmetic.E.ConstantHAbcStatementCondition.subgroupInProof_14 n k := by unfold Arithmetic.E.ConstantHAbcStatementCondition.subgroupInProof_14 Arithmetic.E.ConstantHAbcStatementCondition.mvPolynomialSupport_3; positivity
    refine depBound_3 (by linarith) (pMemDep_4 (y := ∑ l, |mvPolynomialInProof_70 (s := s) n k τ u l|) t0
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun l => ?_) h2 h3)
    have h4 := (le_abs_self _).trans (Finset.single_le_sum (f := fun l => |mvPolynomialInProof_70 (s := s) n k τ u l|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ l))
    rcases l with l | l | l
    · exact le_of_eq (by simp only [mvPolynomialInProof_70, inlSubgroup, inlInr_3, Arithmetic.E.ConstantHAbcStatementCondition.algebraicIndependent_2]; ring)
    · exact le_of_eq (by simp only [mvPolynomialInProof_70, inlSubgroup, inlInr_3, Arithmetic.E.ConstantHAbcStatementCondition.algebraicIndependent_2]; ring)
    · simpa only [inlInr_3, Arithmetic.E.ConstantHAbcStatementCondition.algebraicIndependent_2, mul_zero, mul_one, zero_add] using h4
  obtain ⟨S, hS⟩ : ∃ S, S = Submodule.span _ {subfieldInProof_41 p n (arithmeticAllDegreesForm_6 (ι := ι) s) g i f} ⊔
    submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n (traceEqMul k) (evalWittVector_2 p n (relativeLogHeightImpl n k τ E ρ u)) ⊔ null p (ResidueGeometry.PrimeFieldClosure p) n (traceEqMul k)
      (evalWittVector_2 p n (relativeLogHeightImpl n k τ E ρ u)) (mvPolynomialInProof_70 n k τ u) (inrAevalIff_2 k γ) (subfieldInProof_41 p n (arithmeticAllDegreesForm_6 s) g) i := ⟨_, rfl⟩
  have s1 : Submodule.span _ {subfieldInProof_41 p n (arithmeticAllDegreesForm_6 (ι := ι) s) g i f} ⊔
    submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n (traceEqMul k) (evalWittVector_2 p n (relativeLogHeightImpl n k τ E ρ u)) ≤ S := hS ▸ le_sup_left
  have s2 : null p (ResidueGeometry.PrimeFieldClosure p) n (traceEqMul k) (evalWittVector_2 p n (relativeLogHeightImpl n k τ E ρ u)) (mvPolynomialInProof_70 n k τ u) (inrAevalIff_2 k γ)
    (subfieldInProof_41 p n (arithmeticAllDegreesForm_6 s) g) i ≤ S := hS ▸ le_sup_right
  rw [← hS]
  obtain ⟨Z, hZImpl⟩ : ∃ Z : Submodule (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n),
      ∀ X, X ∈ Z ↔ supportMonomial_2 p _ n k hn τ (arithmeticInProof_29 n k) (Φ X) ∈ S * submoduleDep p _ _ 1 (2 * (arithmeticInProof_29 n k : ℝ)) :=
    ⟨(S * submoduleDep p _ _ 1 (2 * (arithmeticInProof_29 n k : ℝ))).comap (({
      toFun := supportMonomial_2 p _ n k hn τ (arithmeticInProof_29 n k)
      map_add' := fun F G => (law _ 0 F G).2.2.1
      map_smul' := fun c F => (law _ 0 F F).2.2.2.1 c } : _ →ₗ[ResidueGeometry.PrimeFieldClosure p] _) ∘ₗ Φ.toLinearMap), fun _ => Iff.rfl⟩
  have matrixValuationSubring : g i ≤ k := (hγ i hi).1
  have toLexIdentity : ∀ j ≤ i, null p _ n k (evalWittVector_2 p n ρ) τ γ (subfieldInProof_41 p n u g) j * submoduleDep p _ _ 1 k ≤ Z := by
    intro j hj
    induction j with
    | zero => exact (Submodule.bot_mul _).le.trans bot_le
    | succ j ihjImpl =>
      rw [nullIdentity, Submodule.sup_mul]
      refine sup_le (ihjImpl (by omega)) (Submodule.mul_le.2 fun Q hQ A hA => (hZImpl _).2 ?_)
      obtain ⟨w, hw⟩ := ih j hj (by omega) Q hQ
      have logBound := powBoundInProof_390 (n := n) hk (hγ j (by omega)).2.2
      obtain ⟨b, hb⟩ : ∃ b, arithmeticInProof_29 n k = arithmeticInProof_15 n k γ j + b := Nat.exists_eq_add_of_le (by omega)
      have hb' : (n : ℝ) * k + b ≤ 2 * arithmeticInProof_29 n k := by exact_mod_cast (show n * k + b ≤ 2 * arithmeticInProof_29 n k by omega)
      have e := mul w (depBound_3 (Nat.cast_le.2 (show _ ≤ b by omega)) (cof A hA).1)
      rw [← hb] at e
      rw [map_mul, e]
      exact Submodule.mul_mem_mul (s2 (nullBound p _ n _ _ _ _ _ hj hw)) (depBound_3 hb' (dg b (cof A hA).2))
  have factorialBound : P ∈ Z := by
    refine (?_ : _ ≤ Z) ((Submodule.mem_iInf _).1 hSumMemRange.2 f)
    rw [Submodule.sup_mul, Submodule.sup_mul]
    refine sup_le (sup_le ?_ ?_) (toLexIdentity i le_rfl) <;> refine Submodule.mul_le.2 fun c hc A hA => ?_
    · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hc
      rw [smul_mul_assoc]
      exact Z.smul_mem t ((hZImpl _).2 (mul_le_mul' s1 le_rfl (mvPolynomialIffValuation i hi matrixValuationSubring A hA).2))
    · exact (hZImpl _).2 (mul_le_mul' (le_sup_right.trans s1) le_rfl (rel c hc A hA).2)
  obtain ⟨a, ha⟩ : ∃ a, arithmeticInProof_29 n k = arithmeticInProof_15 n k γ i + a := Nat.exists_eq_add_of_le (by omega)
  have ha' : (a : ℝ) ≤ arithmeticInProof_29 n k := Nat.cast_le.2 (by omega)
  have hCastLeIdentity_2 : (g i : ℝ) ≤ k := Nat.cast_le.2 matrixValuationSubring
  have e := mul wt (depMembership_15 (Nat.cast_nonneg a))
  have e1 : supportMonomial_2 (ι := ι) (φ := Unit) (s := s) p (ResidueGeometry.PrimeFieldClosure p) n k hn τ a 1 = inrInl_9 p _ n hn ^ a := by
    rw [inrInl_9, ← pow_mul]
    exact (law 0 _ 0 0).2.1
  rw [← ha, mul_one, e1] at e
  rw [hZImpl, e] at factorialBound
  obtain ⟨α, β, γ', hα, hβ, hγ', honeImpl⟩ := (finsuppSingle_6 ⟨i, hi⟩).2 a (g i)
  have toFunFinsupp : subfieldInProof_41 p n (arithmeticAllDegreesForm_6 (ι := ι) s) g i f = grpOver p _ _ (X (inrInProof ⟨i, hi⟩ () 0)) ^ g i := by
    simp only [subfieldInProof_41, arithmeticAllDegreesForm_6, Arithmetic.E.ConstantHAbcStatementCondition.inrAevalIff, hi, dite_true]
  rw [← toFunFinsupp] at honeImpl
  have hb := (finsuppSingle_6 ⟨i, hi⟩).1
  generalize supportMonomial_2 p (ResidueGeometry.PrimeFieldClosure p) n k hn τ (arithmeticInProof_15 n k γ i) (Φ P) = T at factorialBound derivationSubmodule ⊢
  rw [← mul_one T, honeImpl, mul_add, mul_add, ← mul_assoc, mul_left_comm T, mul_left_comm T]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · have := Submodule.mul_mem_mul factorialBound hα
    rw [mul_assoc S] at this
    exact mul_le_mul' le_rfl (depBound_13.trans (depBound_3 (by linarith))) this
  · exact Submodule.mul_mem_mul (s1 (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
      (depBound_3 (by linarith) (mulMemDep derivationSubmodule hβ))
  · exact Submodule.mul_mem_mul (s1 (Submodule.mem_sup_right hb)) (depBound_3 (by linarith) (mulMemDep derivationSubmodule hγ'))

end Arithmetic.AllDegreesForm.WeightedHomogenization
