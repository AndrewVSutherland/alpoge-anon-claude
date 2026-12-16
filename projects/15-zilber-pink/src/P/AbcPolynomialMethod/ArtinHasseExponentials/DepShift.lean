module
public import P.AbcPolynomialMethod.ArtinHasseExponentials.Shift

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ProdEqOneDepTheory
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {K A : Type} [Field K] [CharP K p] [CommRing A] [Algebra K A]
  {F : FamImpl K A (elimInr dep → ℕ)} {D : ℕ} {n : elimInr dep → ℕ → A}


variable (p c) in
structure SubalgebraCarrier (F : FamImpl K A (elimInr dep → ℕ)) (D : ℕ) (n : elimInr dep → ℕ → A) (M : ℕ)
    (ν : ι → ℕ → A) : Prop where
  le : ∀ l, dep l ≤ M
  mem : ∀ l i, ν l i ∈ (F.comapSubmodule (shift p D)).G (DepCondition p (Pi.single l (p ^ i)))
  nil : ∀ l i, ν l i ^ p ^ dep l = 0
  eq : charPIsLocalRing p c D n = ∏ l, ∏ i ∈ Finset.range M, cardEqAlgebraMap p dep c l i (ν l i)

omit [DecidableEq ι] in
theorem ptsLeEval [DecidableEq ι] (T : idealMvPowerSeries A dep) :
    ∃ M, (∀ l, dep l ≤ M) ∧ ∀ I l, p ^ M ≤ mapDomainEqDegree p I l → T.coeff I = 0 := by
  obtain ⟨N, hN⟩ := (T.support.image fun I => ∑ l, mapDomainEqDegree p I l).exists_le
  refine ⟨N + ∑ l, dep l, fun l => le_add_left (Finset.single_le_sum (by simp) (Finset.mem_univ l)),
    fun I l h => by_contra fun hI => ?_⟩
  have := (Finset.single_le_sum (f := mapDomainEqDegree p I) (by simp) (Finset.mem_univ l)).trans
    (hN _ (Finset.mem_image_of_mem _ (mem_support_iff.2 hI)))
  have := Nat.lt_pow_self (n := N + ∑ l, dep l) (Fact.out : p.Prime).one_lt
  omega

theorem FamElimInrDepNilData.existsSubalgebraCarrier (h : FamElimInrDepNilData p F D n) (hc : WittVectorRangeCoeffToZModData p c) : ∃ M ν, SubalgebraCarrier p c F D n M ν := by
  obtain ⟨M, hd, hM⟩ := ptsLeEval (p := p) (charPIsLocalRing p c D n)
  obtain ⟨ν, hm, hn, e⟩ := (h.nilInProof hc).appIdentity_2 hc K M hM
  exact ⟨M, ν, hd, fun l i => h.comapSubmoduleBound_7 _ (hm l i), hn, e⟩

variable {M : ℕ} {ν : ι → ℕ → A}

theorem SubalgebraCarrier.genIdentity_17 (g : SubalgebraCarrier p c F D n M ν) (h : FamElimInrDepNilData p F D n) (hc : WittVectorRangeCoeffToZModData p c) (β : elimInr dep) :
    ν β.1.1 (dep β.1.1 - 1 - β.1.2) - n β D ∈
      (F.comapSubmodule (shift p D)).G (AffineHeightCondition p (Finsupp.single β 1)) := by
  have hl : 0 < dep β.1.1 := (Nat.zero_le _).trans_lt β.2
  have hi : dep β.1.1 - 1 - β.1.2 < M := by have := β.2; have := g.le β.1.1; omega
  have h1 := depMemSingle (c := c) hc (valueEqZero_53 K) depConditionDep mapAddAddLeAdd
    (F := F.comapSubmodule (shift p D)) (Finset.univ ×ˢ Finset.range M)
    (fun a _ => g.mem a.1 a.2) (fun a _ => g.nil a.1 a.2) hl
    (dep β.1.1 - 1 - β.1.2)
  simp only [Finset.prod_product, ← g.eq, Finset.sum_product_right, ite_and, Finset.sum_ite_eq',
    Finset.mem_univ, Finset.mem_range, hi, if_true] at h1
  have h2 := sub_mem (h.coeffMemComapSubmodule hc β hl) h1
  rw [sub_sub_sub_cancel_left] at h2
  exact (F.comapSubmodule _).mono (fun _ hs => DepConditionDegreeCondition.finsuppSingle_18 hs) h2

theorem SubalgebraCarrier.lead (g : SubalgebraCarrier p c F D n M ν) (h : FamElimInrDepNilData p F D n) (hc : WittVectorRangeCoeffToZModData p c) (a : ProjectiveVarietiesCondition dep) :
    ∏ β : elimInr dep, ν β.1.1 (dep β.1.1 - 1 - β.1.2) ^ a β - ∏ β, n β D ^ a β ∈
      (F.comapSubmodule (shift p D)).G (AffineHeightCondition p a) := by
  have hy : ∀ β, n β D ∈ (F.comapSubmodule (shift p D)).G (subInProof_13 p (Finsupp.single β 1)) := fun β =>
    (F.comapSubmodule _).mono (fun s hs => by rw [hs, pow_zero]; exact ⟨fun _ => rfl, le_rfl⟩)
      (h.addMemComapSubmodule β 0)
  have key := (F.comapSubmodule (shift p D)).natDegreeEqCoeff (R' := AffineHeightCondition p) depInProof_63 (fun _ _ h => ⟨h.1, h.2.le⟩)
    addIdentityAddLtAddOfLtOfLe Finset.univ (a := fun β => a β • Finsupp.single β 1)
    (x := fun β => ν β.1.1 (dep β.1.1 - 1 - β.1.2) ^ a β) (y := fun β => n β D ^ a β)
    (fun β _ => (F.comapSubmodule _).comapLinearMap depInProof_63 (hy β) _) fun β _ =>
      (F.comapSubmodule _).powMembership_9 (R' := AffineHeightCondition p) depInProof_63 (fun _ _ h => ⟨h.1, h.2.le⟩) addIdentityAddLtAddOfLtOfLe (hy β)
        (g.genIdentity_17 h hc β) _
  simpa only [Finsupp.smul_single_one, Finsupp.univ_sum_single] using key

omit [DecidableEq ι] in
theorem depEqRange {R : Type} [CommMonoid R] (g : ι → ℕ → R) :
    ∏ β : elimInr dep, g β.1.1 β.1.2 = ∏ l, ∏ k ∈ Finset.range (dep l), g l k := by
  refine Eq.trans ?_ (Finset.prod_sigma Finset.univ (fun l => Finset.range (dep l))
    (fun x => g x.1 x.2))
  exact Finset.prod_bij' (fun β _ => ⟨β.1.1, β.1.2⟩) (fun x hx => ⟨(x.1, x.2), by simpa using hx⟩)
    (fun β _ => by simpa using β.2) (fun _ _ => Finset.mem_univ _) (fun _ _ => rfl)
    (fun _ _ => rfl) fun _ _ => rfl

private theorem elimInrMemRange {S : (elimInr dep → ℕ) → Prop} (hS : ∀ w w', S w → S (w + w'))
    (E : ι → ℕ → A) (hE : ∀ l i, E l i ∈ F.G fun _ => True)
    (hEImpl : ∀ l i, dep l ≤ i → E l i - 1 ∈ F.G S) (hM : ∀ l, dep l ≤ M) :
    ∏ β : elimInr dep, E β.1.1 (dep β.1.1 - 1 - β.1.2) - ∏ l, ∏ i ∈ Finset.range M, E l i ∈ F.G S := by
  have e : ∀ l, ∏ i ∈ Finset.range M, E l i =
      (∏ k ∈ Finset.range (dep l), E l (dep l - 1 - k)) * ∏ i ∈ Finset.Ico (dep l) M, E l i :=
    fun l => by rw [Finset.prod_range_reflect (E l), Finset.prod_range_mul_prod_Ico _ (hM l)]
  rw [depEqRange fun l k => E l (dep l - 1 - k), Finset.prod_congr rfl fun l _ => e l,
    Finset.prod_mul_distrib, show ∀ x q : A, x - x * q = -((q - 1) * x) from fun _ _ => by ring]
  exact neg_mem (F.mul (fun w w' hw _ => hS w w' hw)
    (F.prodMemSub hS _ fun l _ => F.prodMemSub hS _ fun i hi =>
      hEImpl l i (Finset.mem_Ico.1 hi).1)
    (F.prodGtTrue _ fun l _ => F.prodGtTrue _ fun i _ => hE l _))

theorem SubalgebraCarrier.valuationIdentity_4 (g : SubalgebraCarrier p c F D n M ν) (h : FamElimInrDepNilData p F D n) (hc : WittVectorRangeCoeffToZModData p c) (z : ι → ℤ) :
    ∏ β : elimInr dep, rangeCoeff_3 c (dep β.1.1) (z β.1.1 : WittVector p A)
        (ν β.1.1 (dep β.1.1 - 1 - β.1.2)) -
      ∏ β : elimInr dep, ∏ k ∈ Finset.range (β.1.2 + 1),
        rangeCoeff_3 c (β.1.2 + 1) (z β.1.1 : WittVector p A) (n β (D + k)) ∈
      F.G fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
  rw [← h.depEqElimInr hc z, g.eq]
  simp only [map_prod, depIdentity_16 (valueEqZero_53 (A := A) K)]
  refine elimInrMemRange (fun w w' hw => hw.trans (Finset.sum_le_sum fun β _ => by gcongr; simp))
    (fun l i => rangeCoeff_3 c (dep l) (z l : WittVector p A) (ν l i))
    (fun l i => wittVectorMemN (p := p) hc.zero
      (F.powGtTrue (F.mono (fun _ _ => trivial) (g.mem l i))) _ _)
    (fun l i hi => wittVectorMemN_2 (p := p) hc.zero (fun s => ?_) _ _) g.le
  have := (F.comapSubmodule (shift p D)).comapLinearMap depConditionDep (g.mem l i) (s + 1)
  rw [← Pi.single_smul, smul_eq_mul] at this
  refine F.mono ?_ this
  rintro w ⟨s', hs', rfl⟩
  exact hs'.logBound_12 ((Nat.pow_le_pow_right (Fact.out : p.Prime).pos hi).trans
    (Nat.le_mul_of_pos_left _ s.succ_pos)) D

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ProdEqOneDepTheory
