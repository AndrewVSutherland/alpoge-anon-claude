module
public import P.AbcPolynomialMethod.WittGroupRepresentations.Forms
public import P.AbcPolynomialMethod.NullSpaceVanishing.CombIdentity
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.EvalEqZero
public import P.AbcPolynomialMethod.VanishingRuleSystems.PrimeSubmodule

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open MvPolynomial

set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ} {N : ℝ}

theorem addBound_93 (m : ℕ) (l : Fin 7) : depInProof_17 (m + 1) l ≤ m + 1 := by unfold depInProof_17; split_ifs <;> omega

theorem submoduleDepIdentity_2 {z : PrimePowerModules.Pt (ZMod (p ^ (m + 1)))} {z' : PrimePowerModules.Pt ℤ} {ω : Fin 7 →
    ℝ} {θ : ℝ}
    (h : ∀ l, ω l ≠ 0 → z l = (z' l : ZMod (p ^ (m + 1)))) :
    submoduleDep_4 (depInProof_17 (m + 1)) K (evalNeZero_5 p K z) ω θ = submoduleDep_4 (depInProof_17 (m + 1)) K (wittVector_2 p K z') ω θ := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine depIdentity_11 fun l hl => wittVectorIdentity_5 ?_
  have e : ((z l).val : ℤ) ≡ z' l [ZMOD (p : ℤ) ^ (m + 1)] := by
    rw [h l hl, ZMod.val_intCast]
    exact_mod_cast Int.mod_modEq _ _
  exact e.of_dvd (pow_dvd_pow _ (addBound_93 m l))

variable (p K m N) in
def submoduleInProof_329 : IhCases (PrimePowerModules.Pt ℤ) → Submodule K (DualSubmoduleDepCarrier p (depInProof_17 (m + 1)) K N)
  | .t z T θ => natDegreeEqPolynomial p _ K N (submoduleDep_4 _ K (wittVector_2 p K z) (valuationLtOne_2 T) (θ * N))
  | .c ω γ => natDegreeEqPolynomial p _ K N (submoduleDep_6 p _ K (fun l => (ω l : ℝ)) (γ * N))

theorem mvPolynomialIdentity_176 (x : submoduleInProof_6 (IhCases (PrimePowerModules.Pt ℤ))) :
    (up (ZMod (p ^ (m + 1))) x).eval (submoduleSubfield_11 p K (m + 1) N) = x.eval (submoduleInProof_329 p K m N) := by
  rw [up, submoduleInProof_6.map, submoduleInProof_6.evalIdentity_8]
  congr 1
  funext a
  cases a with
  | t z T θ =>
    simp only [submoduleInProof_6.eval.eq_1, IhCases.map, submoduleSubfield_11, submoduleInProof_329]
    exact congrArg (natDegreeEqPolynomial p _ K N) (submoduleDepIdentity_2 (K := K) fun _ _ => rfl)
  | c ω γ => rfl

theorem submoduleIffEval_3 {α : Type} {f : α → Submodule K (DualSubmoduleDepCarrier p (depInProof_17 (m +
    1)) K N)} {x₀ : submoduleInProof_6 α} {L : List (submoduleInProof_6 α)}
    {Q : idealMvPowerSeries K (depInProof_17 (m + 1))} : Q ∈ mvPolynomialIffAeval p _ K N ((submoduleInProof_6.submoduleInProof_45 x₀ L).eval f) ↔
      Q ∈ mvPolynomialIffAeval p _ K N (x₀.eval f) ∧ ∀ x ∈ L, Q ∈ mvPolynomialIffAeval p _ K N (x.eval f) := by
  induction L with
  | nil => simp [submoduleInProof_6.submoduleInProof_45]
  | cons x L ih =>
    rw [show submoduleInProof_6.submoduleInProof_45 x₀ (x :: L) = x.sup (submoduleInProof_6.submoduleInProof_45 x₀ L) from rfl, submoduleInProof_6.eval.eq_2, depIdentity_34,
        Submodule.mem_inf, ih, List.forall_mem_cons]
    tauto

theorem valueEqZero_276 {V : Type} [AddCommGroup V] [Module K V] {A B : Submodule K V} (h : A ≤
    B) : finrankInProof A B = 0 := by
  rw [finrankInProof, sup_eq_right.2 h, sub_self]

theorem valueNonneg_21 (T : Finset (Fin 7)) (l : Fin 7) : 0 ≤ valuationLtOne_2 T l :=
    by unfold valuationLtOne_2; split_ifs <;> norm_num

theorem submoduleDepBound_24 {y : Pt p (Fin 7) K} {ω ω' : Fin 7 → ℝ} (h : ∀ l, ω l ≤ ω' l) {θ : ℝ} :
    submoduleDep_4 (depInProof_17 (m + 1)) K y ω θ ≤ submoduleDep_4 (depInProof_17 (m + 1)) K y ω' θ := by
  intro Q hQ
  rw [depEqZero_2] at hQ ⊢
  exact fun I hI => hQ I ((supportIdentitySumLeSumLe h I).trans hI)

theorem unfoldExactsLe_2 {T T' : Finset (Fin 7)} (h : T ⊆ T') (l : Fin 7) : valuationLtOne_2 T l ≤ valuationLtOne_2 T' l := by
  unfold valuationLtOne_2
  by_cases hl : l ∈ T
  · simp [hl, h hl]
  · simp only [hl, ↓reduceIte]; split_ifs <;> norm_num

theorem submoduleDepIdentity_5 {z z' : PrimePowerModules.Pt (ZMod (p ^ (m +
    1)))} {T : Finset (Fin 7)} {θ : ℝ} (h : ∀ l ∈ T, z l = z' l) :
    submoduleDep_4 (depInProof_17 (m + 1)) K (evalNeZero_5 p K z) (valuationLtOne_2 T) θ = submoduleDep_4 (depInProof_17 (m +
        1)) K (evalNeZero_5 p K z') (valuationLtOne_2 T) θ := by
  refine depIdentity_11 fun l hl => ?_
  have hT : l ∈ T := by_contra fun hn => hl (by simp [valuationLtOne_2, hn])
  simp only [evalNeZero_5, wittVector_2, h l hT]

theorem expIdentityIdentity_8 : (fun l => (FrameElimCondition.expIdentity_19 l : ℝ)) = valuationLtOne_2 {4, 5, 6} := by
  funext l; fin_cases l <;> simp [FrameElimCondition.expIdentity_19, valuationLtOne_2]

private theorem submoduleDualAnnihilatorAntiLe {A B : Submodule K (idealMvPowerSeries K (depInProof_17 (m + 1)))} (h : A ≤ B) :
    natDegreeEqPolynomial p _ K N B ≤ natDegreeEqPolynomial p _ K N A :=
  Submodule.dualAnnihilator_anti (Submodule.comap_mono h)

theorem submoduleSubfieldBound_5 {z z' : PrimePowerModules.Pt (ZMod (p ^ (m +
    1)))} {T T' : Finset (Fin 7)} {θ : ℝ} (hT : T ⊆ T')
    (h : ∀ l ∈ T, z l = z' l) : submoduleSubfield_11 p K (m + 1) N (.t z T' θ) ≤ submoduleSubfield_11 p K (m + 1) N (.t z' T θ) := by
  refine submoduleDualAnnihilatorAntiLe ?_
  rw [← submoduleDepIdentity_5 h]
  exact submoduleDepBound_24 (unfoldExactsLe_2 hT)

theorem submoduleSubfieldBound_4 {z z' : PrimePowerModules.Pt (ZMod (p ^ (m +
    1)))} {T T' : Finset (Fin 7)} {θ θ' : ℝ} (hT : T ⊆ T')
    (h : ∀ l ∈ T, (l : ℕ) < 4 → z l = z' l) :
    submoduleSubfield_11 p K (m + 1) N (.t z T' θ') ≤ submoduleSubfield_11 p K (m + 1) N (.t z' T (θ' + θ)) ⊔ submoduleSubfield_11 p K (m +
            1) N (.c FrameElimCondition.expIdentity_19 θ) := by
  set S := T.filter fun l : Fin 7 => (l : ℕ) < 4
  have hS : ∀ l ∈ S, z' l = z l := fun l hl => ((Finset.mem_filter.1 hl).elim (h l)).symm
  have hw : ∀ l, valuationLtOne_2 T l ≤ valuationLtOne_2 S l + (FrameElimCondition.expIdentity_19 l : ℝ) := by
    intro l
    rw [congrFun expIdentityIdentity_8 l]
    unfold valuationLtOne_2
    split_ifs with h1 h2 h3 <;> try norm_num
    exact h2 (Finset.mem_filter.2 ⟨h1, by fin_cases l <;> simp_all⟩)
  rw [depIff]
  simp only [submoduleSubfield_11, depIdentity_34, depIdentity_12]
  rintro Q ⟨⟨h1, hO⟩, h2, -⟩
  refine ⟨?_, hO⟩
  rw [add_mul] at h1
  have h3 := qMemDep_10 (fun l => NNReal.coe_nonneg _) hw h1 h2
  rw [submoduleDepIdentity_5 hS] at h3
  exact submoduleDepBound_24 (unfoldExactsLe_2 ((Finset.filter_subset _ _).trans hT)) h3

theorem memMapMemToListMem {d B : ℕ} {ω : Fin d → ℤ} (h : ∀ i, 0 ≤ ω i ∧ ω i ≤ B) : ω ∈ normLePow d B := by
  simp only [normLePow, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
  refine ⟨fun i => ⟨(ω i).toNat, by have := h i; omega⟩, funext fun i => ?_⟩
  simp [Int.toNat_of_nonneg (h i).1]

private theorem sigIdentity {A B : Type} [CommRing A] [CommRing B] (f : A →+*
    B) (v : Fin 3) (e : ℕ) (z : Fin 3 → A)
    (l : Fin 7) : f (sig v e z l) = sig v e (fun i => f (z i)) l := by
  fin_cases v <;> fin_cases l <;> simp [sig]

private theorem finCasesGt_6 {A B : Type} [CommRing A] [CommRing B] (f : A →+*
    B) (v : Fin 3) (z : Fin 2 → A)
    (l : Fin 7) : f (univToList_2 v z l) = univToList_2 v (fun i => f (z i)) l := by
  fin_cases v <;> fin_cases l <;> simp [univToList_2]

theorem mvPolynomialEqSig (v : Fin 3) (e : ℕ) (ω : Fin 3 → ℤ) :
    (fun l => eval ω (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) l)) = sig v e ω := by
  funext l
  rw [sigIdentity (eval ω)]
  simp

theorem mvPolynomialIdentity_184 (v : Fin 3) (ω : Fin 2 → ℤ) :
    (fun l => eval ω (univToList_2 v (X : Fin 2 → MvPolynomial (Fin 2) ℤ) l)) = univToList_2 v ω := by
  funext l
  rw [finCasesGt_6 (eval ω)]
  simp

theorem mvPolynomialLeAdd_11 (v : Fin 3) (e : ℕ) (l : Fin 7) :
    (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) l).totalDegree ≤ e + 1 := by
  have hm : ((X 1 : MvPolynomial (Fin 3) ℤ) ^ e * X 2).totalDegree ≤ e + 1 :=
    (totalDegree_mul _ _).trans (add_le_add ((totalDegree_pow _ _).trans (by simp)) (by simp))
  have hs : ((X 1 : MvPolynomial (Fin 3) ℤ) ^ e * X 2 - X 0).totalDegree ≤ e + 1 :=
    (totalDegree_sub _ _).trans (max_le hm (by simp))
  fin_cases v <;> fin_cases l <;> simp [sig] <;> first | exact hm | exact hs

theorem mvPolynomialLeOne_21 (v : Fin 3) (l : Fin 7) : (univToList_2 v (X : Fin 2 →
    MvPolynomial (Fin 2) ℤ) l).totalDegree ≤ 1 := by
  fin_cases v <;> fin_cases l <;> simp [univToList_2]
  exact (totalDegree_add _ _).trans (max_le (by simp) (by simp))

theorem sigIdentity_4 {A : Type} [CommRing A] (v : Fin 3) (e : ℕ) (z : Fin 3 → ℤ) (l : Fin 7) :
    sig v e (fun i => (z i : A)) l = (sig v e z l : ℤ) := by
  simpa using (sigIdentity (Int.castRingHom A) v e z l).symm

theorem castRingHomGt {A : Type} [CommRing A] (v : Fin 3) (z : Fin 2 → ℤ) (l : Fin 7) :
    univToList_2 v (fun i => (z i : A)) l = (univToList_2 v z l : ℤ) := by
  simpa using (finCasesGt_6 (Int.castRingHom A) v z l).symm

theorem submoduleDepBound_14 : submoduleDep_5 p (depInProof_17 (m + 1)) K N ≤ submoduleDep p _ K 1 N :=
  fun _ hQ => depIffSupport.2 fun a ha => (depIffSupport_4.1 hQ a ha).le

theorem addIdentity_385 (a b : ℝ) (x : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    asIdealEqP p ![a, b] x = a * asIdealEqP p (valuationLtOne_2 {0}) x + b * asIdealEqP p (valuationLtOne_2 {1}) x := by
  simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  obtain ⟨⟨l, j⟩, hj⟩ := v
  fin_cases l <;> simp [valuationLtOne_2] <;> ring

theorem valueEqZero_664 : wittVector_2 p K (0 : Fin 7 → ℤ) = 0 := by
  funext l
  simp [wittVector_2]

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
