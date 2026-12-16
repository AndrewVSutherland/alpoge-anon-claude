import P.AbcPolynomialMethod.GrowthSteps.MvPolynomial

noncomputable section

namespace ExplicitBounds.WittVectorMonotoneTheory
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section submoduleInProof_137
variable (S : Type) [CommRing S]

private def submoduleInProof_137 : WittVectorDegrees.MulCompatibleAddSubgroups S where
  F x := if 0 ≤ x then ⊤ else ⊥
  one := by simp
  mul {x y a b} ha hb := by
    by_cases hx : 0 ≤ x
    · by_cases hy : 0 ≤ y
      · simp [add_nonneg hx hy]
      · simp only [hy, ite_false, AddSubgroup.mem_bot] at hb
        rw [hb, mul_zero]
        exact zero_mem _
    · simp only [hx, ite_false, AddSubgroup.mem_bot] at ha
      rw [ha, zero_mul]
      exact zero_mem _

variable {S}

private theorem submoduleIff_22 {x : ℤ} {a : S} : a ∈ (submoduleInProof_137 S).F x ↔ 0 ≤ x ∨ a = 0 := by
  change a ∈ (if 0 ≤ x then ⊤ else ⊥ : AddSubgroup S) ↔ _
  split_ifs with h <;> simp [h]

private theorem monotoneSubmodule : Monotone (submoduleInProof_137 S).F := fun _ _ h _ ha =>
  submoduleIff_22.2 ((submoduleIff_22.1 ha).imp_left h.trans')

private theorem submoduleInProof_315 {p m : ℕ} (a : WittVector p S) : WittVectorDegrees.AnalyticAtCondition (submoduleInProof_137 S) 0 m a :=
  fun _ _ => submoduleIff_22.2 (Or.inl (by simp))

end submoduleInProof_137

section submoduleInProof_82
variable {p : ℕ} [Fact p.Prime] {σ R : Type} [CommRing R] {F : WittVectorDegrees.MulCompatibleAddSubgroups R} {m : ℕ}

private theorem finsuppGtPow (z : σ → WittVector p R) (γ : σ → ℤ)
    (hz : ∀ v, WittVectorDegrees.AnalyticAtCondition F (γ v) m (z v)) (d : σ →₀ ℕ) :
    WittVectorDegrees.AnalyticAtCondition F (Finsupp.weight γ d) m (d.prod fun v e => z v ^ e) := by
  induction d using Finsupp.induction with
  | zero => simpa using (WittVectorDegrees.AnalyticAtCondition.ackMembership : WittVectorDegrees.AnalyticAtCondition F 0 m (1 : WittVector p R))
  | single_add v k b _ _ ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun v e => z v ^ e) (pow_zero _), map_add,
      Finsupp.weight_single, nsmul_eq_mul]
    exact ((hz v).pow k).mul ih

private theorem powZeroSubSelf_2 {z z' : WittVector p R} {γ δ : ℤ} (hz : WittVectorDegrees.AnalyticAtCondition F γ m z)
    (hz' : WittVectorDegrees.AnalyticAtCondition F γ m z') (hd : WittVectorDegrees.AnalyticAtCondition F (δ + γ) m (z - z')) (k : ℕ) :
    WittVectorDegrees.AnalyticAtCondition F (δ + k * γ) m (z ^ k - z' ^ k) := by
  rcases k with _ | k
  · simpa using (WittVectorDegrees.AnalyticAtCondition.aevalIff : WittVectorDegrees.AnalyticAtCondition F δ m (0 : WittVector p R))
  rw [← geom_sum₂_mul]
  refine ((WittVectorDegrees.AnalyticAtCondition.mprInProof (γ := k * γ) fun i hi => ?_).mul hd).of_eqImpl (by push_cast; ring)
  have hi : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  refine ((hz.pow i).mul (hz'.pow (k + 1 - 1 - i))).of_eqImpl ?_
  rw [Nat.add_sub_cancel, Nat.cast_sub hi]
  ring

private theorem finsuppGtPow_2 (z z' : σ → WittVector p R) (γ : σ → ℤ) (δ : ℤ)
    (hz : ∀ v, WittVectorDegrees.AnalyticAtCondition F (γ v) m (z v)) (hz' : ∀ v, WittVectorDegrees.AnalyticAtCondition F (γ v) m (z' v))
    (hd : ∀ v, WittVectorDegrees.AnalyticAtCondition F (δ + γ v) m (z v - z' v)) (d : σ →₀ ℕ) :
    WittVectorDegrees.AnalyticAtCondition F (δ + Finsupp.weight γ d) m
      ((d.prod fun v e => z v ^ e) - d.prod fun v e => z' v ^ e) := by
  induction d using Finsupp.induction with
  | zero => simpa using (WittVectorDegrees.AnalyticAtCondition.aevalIff : WittVectorDegrees.AnalyticAtCondition F δ m (0 : WittVector p R))
  | single_add v k b _ _ ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun v e => z v ^ e) (pow_zero _),
      Finsupp.prod_single_index (h := fun v e => z' v ^ e) (pow_zero _), map_add,
      Finsupp.weight_single, nsmul_eq_mul,
      show ∀ a a' c c' : WittVector p R, a * c - a' * c' = a * (c - c') + (a - a') * c' from
        fun _ _ _ _ => by ring]
    exact ((((hz v).pow k).mul ih).of_eqImpl (by ring)).add
      (((powZeroSubSelf_2 (hz v) (hz' v) (hd v) k).mul (finsuppGtPow z' γ hz' b)).of_eqImpl (by ring))

end submoduleInProof_82

section weights

private theorem powEqFinsupp_4 {p : ℕ} [Fact p.Prime] {κ : Type} {m : ℕ}
    (J : ProjectiveVarietiesCondition fun _ : κ => m + 1) :
    asIdealEqP p 1 J * (p : ℝ) ^ m = Finsupp.weight (depInProof_2 p) J := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine mul_left_cancel₀ hp ?_
  rw [← powEqFinsupp (m + 1) J]
  ring

private theorem finsuppEqInl_2 {ν κ : Type} [Fintype ν] [Fintype κ] (a b : ℤ) (d : ν ⊕ κ →₀ ℕ) :
    Finsupp.weight (Sum.elim (fun _ : ν => a) fun _ : κ => b) d =
      a * ∑ l, (d (.inl l) : ℤ) + b * ∑ k, (d (.inr k) : ℤ) := by
  rw [Finsupp.weight_eq_sum, Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
  simp only [Sum.elim_inl, Sum.elim_inr, nsmul_eq_mul, mul_comm]

private theorem oneLeSum {ι : Type} [Fintype ι] {f : ι → ℕ} {i : ι} (h : f i ≠ 0) :
    1 ≤ ∑ i, (f i : ℤ) := by
  have := Finset.single_le_sum (fun j _ => Int.natCast_nonneg (f j)) (Finset.mem_univ i)
  omega

end weights

section points
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

variable (p) in
private abbrev mvPolynomialInProof_97 {ι : Type} {dep : ι → ℕ} (Φ : WittVectorDegrees.MulCompatibleAddSubgroups S) (k : ℤ) :
    WittVectorDegrees.MulCompatibleAddSubgroups (idealMvPowerSeries S dep) :=
  mvPolynomialInProof_29 Φ (k • Finsupp.weight (depInProof_2 p))

private theorem mvPolynomialWittVector_9 {σ : Type} {Φ : WittVectorDegrees.MulCompatibleAddSubgroups S} (w : (σ →₀ ℕ) →+ ℤ) {γ : ℤ} {m : ℕ}
    {a : WittVector p S} (ha : WittVectorDegrees.AnalyticAtCondition Φ γ m a) :
    WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_29 Φ w) γ m (WittVector.map (C : S →+* MvPolynomial σ S) a) := fun j hj => by
  rw [WittVector.map_coeff]
  exact mvPolynomialMembership_4 w (ha j hj)

private theorem depAevalIdentity {ι : Type} {dep : ι → ℕ} (Φ : WittVectorDegrees.MulCompatibleAddSubgroups S) (k : ℤ) (m : ℕ) (l : ι) :
    WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_97 p Φ k) (-k) m (aevalIdentity p dep S l) :=
  univGt _ l m fun v _ => mvPolynomialMembership_3 v (by simp [Finsupp.weight_single, depInProof_2])

end points

section iteration
variable {p : ℕ} [Fact p.Prime] {S ν κ : Type} [CommRing S] [Fintype ν] [Finite κ] {m : ℕ}
  {N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)}

private theorem mvPolynomialEval_10 {Φ : WittVectorDegrees.MulCompatibleAddSubgroups S} (hΦ : Monotone Φ.F) {c : ℕ}
    (hN : ∀ i a, WittVectorDegrees.AnalyticAtCondition Φ c m ((N i).coeff a))
    (hsupp : ∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l))
    {η : Pt p ν (idealMvPowerSeries S fun _ : κ => m + 1)}
    (hc : ∀ i, WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_97 p Φ (2 * c)) (-c) m (η i))
    (h1 : ∀ i, WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_97 p (submoduleInProof_137 S) 1) (-1) m (η i)) (i : ν) :
    WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_97 p Φ (2 * c)) (-c) m
        (eval₂ (WittVector.map C) (Sum.elim η (aevalIdentity p _ S)) (N i)) ∧
      WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_97 p (submoduleInProof_137 S) 1) (-1) m
        (eval₂ (WittVector.map C) (Sum.elim η (aevalIdentity p _ S)) (N i)) := by
  have := Fintype.ofFinite κ
  have key (d : ν ⊕ κ →₀ ℕ) (hd : d ∈ (N i).support) :
      2 ≤ ∑ l, (d (.inl l) : ℤ) + 2 * ∑ k, (d (.inr k) : ℤ) ∧
        1 ≤ ∑ l, (d (.inl l) : ℤ) + ∑ k, (d (.inr k) : ℤ) := by
    have hA : 0 ≤ ∑ l, (d (.inl l) : ℤ) := by positivity
    have hB : 0 ≤ ∑ k, (d (.inr k) : ℤ) := by positivity
    rcases hsupp i d hd with ⟨k, hk⟩ | h
    · constructor <;> linarith [oneLeSum (f := fun k => d (.inr k)) hk]
    · have h2 : (2 : ℤ) ≤ ∑ l, (d (.inl l) : ℤ) := by exact_mod_cast h
      constructor <;> linarith
  rw [eval₂_eq]
  constructor <;> refine WittVectorDegrees.AnalyticAtCondition.mprInProof fun d hd => ?_
  · have hz (v : ν ⊕ κ) : WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_97 p Φ (2 * c))
        (Sum.elim (fun _ : ν => -(c : ℤ)) (fun _ : κ => -(2 * c : ℤ)) v) m
        (Sum.elim η (aevalIdentity p _ S) v) := by
      rcases v with l | l
      · exact hc l
      · exact depAevalIdentity Φ _ m l
    refine ((mvPolynomialWittVector_9 _ (hN i d)).mul (finsuppGtPow _ _ hz d)).mono (monotoneMvPolynomial_2 hΦ _) ?_
    rw [finsuppEqInl_2]
    nlinarith [mul_le_mul_of_nonneg_left (key d hd).1 (Int.natCast_nonneg c)]
  · have hz (v : ν ⊕ κ) : WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_97 p (submoduleInProof_137 S) 1)
        (Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m (Sum.elim η (aevalIdentity p _ S) v) := by
      rcases v with l | l
      · exact h1 l
      · exact depAevalIdentity (submoduleInProof_137 S) 1 m l
    refine ((mvPolynomialWittVector_9 _ (submoduleInProof_315 ((N i).coeff d))).mul (finsuppGtPow _ _ hz d)).mono
      (monotoneMvPolynomial_2 monotoneSubmodule _) ?_
    rw [finsuppEqInl_2]
    linarith [(key d hd).2]

private theorem mvPolynomialSubmodule
    (hsupp : ∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l))
    {η η' : Pt p ν (idealMvPowerSeries S fun _ : κ => m + 1)} {r : ℤ}
    (hη : ∀ i, WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_97 p (submoduleInProof_137 S) 1) (-1) m (η i))
    (existsCongr : ∀ i, WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_97 p (submoduleInProof_137 S) 1) (-1) m (η' i))
    (hd : ∀ i, WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_97 p (submoduleInProof_137 S) 1) (-r - 1) m (η i - η' i)) (i : ν) :
    WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_97 p (submoduleInProof_137 S) 1) (-r - 2) m
      (eval₂ (WittVector.map C) (Sum.elim η (aevalIdentity p _ S)) (N i) -
        eval₂ (WittVector.map C) (Sum.elim η' (aevalIdentity p _ S)) (N i)) := by
  have := Fintype.ofFinite κ
  rw [eval₂_eq, eval₂_eq, ← Finset.sum_sub_distrib]
  refine WittVectorDegrees.AnalyticAtCondition.mprInProof fun d hd' => ?_
  rw [← mul_sub]
  by_cases hA : ∀ l, d (.inl l) = 0
  · have he : (∏ v ∈ d.support, Sum.elim η (aevalIdentity p _ S) v ^ d v) =
        ∏ v ∈ d.support, Sum.elim η' (aevalIdentity p _ S) v ^ d v := by
      refine Finset.prod_congr rfl fun v hvImpl => ?_
      rcases v with l | l
      · exact absurd (hA l) (Finsupp.mem_support_iff.mp hvImpl)
      · rfl
    rw [he, sub_self, mul_zero]
    exact WittVectorDegrees.AnalyticAtCondition.aevalIff
  push Not at hA
  obtain ⟨l, hl⟩ := hA
  have hz (ζ : Pt p ν (idealMvPowerSeries S fun _ : κ => m + 1))
      (hζ : ∀ i, WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_97 p (submoduleInProof_137 S) 1) (-1) m (ζ i)) (v : ν ⊕ κ) :
      WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_97 p (submoduleInProof_137 S) 1) (Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m
        (Sum.elim ζ (aevalIdentity p _ S) v) := by
    rcases v with l | l
    · exact hζ l
    · exact depAevalIdentity (submoduleInProof_137 S) 1 m l
  have hRangeNotMem (v : ν ⊕ κ) : WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_97 p (submoduleInProof_137 S) 1)
      (-r + Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m
      (Sum.elim η (aevalIdentity p _ S) v - Sum.elim η' (aevalIdentity p _ S) v) := by
    rcases v with l | l
    · exact (hd l).of_eqImpl (by simp only [Sum.elim_inl]; ring)
    · simp only [Sum.elim_inr, sub_self]
      exact WittVectorDegrees.AnalyticAtCondition.aevalIff
  refine ((mvPolynomialWittVector_9 _ (submoduleInProof_315 ((N i).coeff d))).mul (finsuppGtPow_2 _ _
      _ _ (hz η hη) (hz η' existsCongr) hRangeNotMem d)).mono (monotoneMvPolynomial_2 monotoneSubmodule _) ?_
  have hB : 0 ≤ ∑ k, (d (.inr k) : ℤ) := by positivity
  have h1 := oneLeSum (f := fun l => d (.inl l)) hl
  rw [finsuppEqInl_2]
  rcases hsupp i d hd' with ⟨k, hk⟩ | h
  · linarith [oneLeSum (f := fun k => d (.inr k)) hk]
  · have h2 : (2 : ℤ) ≤ ∑ l, (d (.inl l) : ℤ) := by exact_mod_cast h
    linarith

end iteration

theorem hsuppEval : PrimeMvPolynomialCondition_29 := by
  intro p _ S ν κ _ _ _ _ Φ m c t N hΦ hN hsupp
  obtain ⟨η, hValueNonneg_21, hη⟩ : ∃ η : ℕ → Pt p ν (idealMvPowerSeries S fun _ : κ => m + 1), η 0 = 0 ∧
      ∀ r i, η (r + 1) i = eval₂ (WittVector.map C) (Sum.elim (η r) (aevalIdentity p _ S)) (N i) :=
    ⟨fun r => (fun η i => eval₂ (WittVector.map C) (Sum.elim η (aevalIdentity p _ S)) (N i))^[r] 0, rfl,
      fun r i => congrFun (Function.iterate_succ_apply' _ _ _) i⟩
  have good (r : ℕ) (i : ν) :
      WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_97 p Φ (2 * c)) (-c) m (η r i) ∧
        WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_97 p (submoduleInProof_137 S) 1) (-1) m (η r i) := by
    induction r generalizing i with
    | zero => simpa [hValueNonneg_21] using ⟨WittVectorDegrees.AnalyticAtCondition.aevalIff, WittVectorDegrees.AnalyticAtCondition.aevalIff⟩
    | succ r ih =>
      rw [hη]
      exact mvPolynomialEval_10 hΦ hN hsupp (fun i => (ih i).1) (fun i => (ih i).2) i
  have diff (r : ℕ) (i : ν) :
      WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_97 p (submoduleInProof_137 S) 1) (-r - 1) m (η (r + 1) i - η r i) := by
    induction r generalizing i with
    | zero => simpa [hValueNonneg_21] using (good 1 i).2
    | succ r ih =>
      rw [hη (r + 1) i, hη r i]
      exact (mvPolynomialSubmodule hsupp (fun i => (good (r + 1) i).2) (fun i => (good r i).2) ih i).of_eqImpl
        (by push_cast; ring)
  have hpmImpl : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  refine ⟨η (t * p ^ m), fun i j hj => ⟨?_, fun J => ?_, ?_⟩⟩
  · rw [submoduleDep_3, mem_restrictSupport_iff]
    intro J hJImpl
    rcases submoduleIff_22.1 (mvPolynomialIffCoeff.1 ((good _ i).2 j hj) J) with h0 | h0
    · rw [Set.mem_ofPred_eq, div_le_iff₀ hpmImpl, powEqFinsupp_4]
      have h1 : (p : ℤ) ^ j ≤ Finsupp.weight (depInProof_2 p) J := by simpa using h0
      exact_mod_cast h1
    · exact absurd h0 (mem_support_iff.mp hJImpl)
  · refine hΦ ?_ (mvPolynomialIffCoeff.1 ((good _ i).1 j hj) J)
    rw [AddMonoidHom.smul_apply, smul_eq_mul, finsuppEqSum_9]
    have h0 : (0 : ℤ) ≤ c * p ^ j := by positivity
    linarith
  · have e : eval₂ (WittVector.map C) (Sum.elim (η (t * p ^ m)) (aevalIdentity p _ S)) (N i) =
        η (t * p ^ m + 1) i := by
      rw [hη]
    rw [e, ← neg_sub, submoduleDep_3, mem_restrictSupport_iff]
    intro J hJImpl
    rcases submoduleIff_22.1 (mvPolynomialIffCoeff.1 ((diff (t * p ^ m) i).existsCharZeroIsAlgClosed j hj) J) with h0 | h0
    · rw [Set.mem_ofPred_eq, ← mul_le_mul_iff_of_pos_right hpmImpl, powEqFinsupp_4]
      have h1 : (1 : ℤ) ≤ (p : ℤ) ^ j :=
        one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
      have h2 : ((t * p ^ m : ℕ) : ℤ) + 1 ≤ (((t * p ^ m : ℕ) : ℤ) + 1) * (p : ℤ) ^ j :=
        le_mul_of_one_le_right (by positivity) h1
      have h3 : ((t * p ^ m : ℕ) : ℤ) ≤ Finsupp.weight (depInProof_2 p) J := by
        simp only [one_smul] at h0
        linarith
      push_cast at h3
      exact_mod_cast h3
    · exact absurd h0 (mem_support_iff.mp hJImpl)

end ExplicitBounds.WittVectorMonotoneTheory
