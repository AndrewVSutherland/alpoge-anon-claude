module
public import P.AbcPolynomialMethod.ArtinHasseExponentials.InrGt
public import P.AbcPolynomialMethod.ArtinHasseExponentials.AffineHeightCondition

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ProdEqOneDepTheory
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {K A : Type} [Field K] [CharP K p] [CommRing A] [Algebra K A]

variable (p) in
structure FamElimInrDepNilData (F : FamImpl K A (elimInr dep → ℕ)) (D : ℕ) (n : elimInr dep → ℕ → A) : Prop where
  mem : ∀ β i, n β i ∈ F.G (· = Pi.single β (p ^ i))
  nil : ∀ β i, n β i ^ p ^ (β.1.2 + 1) = 0
  cut : ∀ β : elimInr dep, ∀ x ∈ F.G fun w => p ^ (D + β.1.2 + 1) ≤ w β, x = 0

omit [Fact p.Prime] in
theorem valueEqZero_53 (K : Type) [Field K] [CharP K p] {A : Type} [CommRing A] [Algebra K A] :
    (p : A) = 0 :=
  (map_natCast (algebraMap K A) p).symm.trans (by rw [CharP.cast_eq_zero, map_zero])

variable {F : FamImpl K A (elimInr dep → ℕ)} {D : ℕ} {n : elimInr dep → ℕ → A}

omit [Fact p.Prime] [Fintype ι] [CharP K p] in
theorem FamElimInrDepNilData.comapLinearMap (h : FamElimInrDepNilData p F D n) (β : elimInr dep) (i s : ℕ) :
    n β i ^ s ∈ F.G (· = Pi.single β (s * p ^ i)) :=
  F.mono (fun _ hw => hw.trans (by rw [← Pi.single_smul, smul_eq_mul]))
    (F.comapLinearMap aIdentity_44 (h.mem β i) s)

omit [Fintype ι] [CharP K p] in
theorem FamElimInrDepNilData.zModEqZero (h : FamElimInrDepNilData p F D n) (β : elimInr dep) {i k : ℕ} (hi : D + β.1.2 + 1 ≤ k + i) :
    n β i ^ p ^ k = 0 :=
  h.cut β _ <| F.mono (fun w hw => by
    rw [hw, Pi.single_eq_same, ← pow_add]
    exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos hi) (h.comapLinearMap β i _)

variable (p c) in
def rangeWittVector (D : ℕ) (n : elimInr dep → ℕ → A) (β : elimInr dep) (z : ℤ) : A :=
  ∏ i ∈ Finset.range D, rangeCoeff_3 c (β.1.2 + 1) ((-z : ℤ) : WittVector p A) (n β i)

omit [Fintype ι] [CharP K p] in
theorem FamElimInrDepNilData.powDistinct_3 (h : FamElimInrDepNilData p F D n) (hc : WittVectorRangeCoeffToZModData p c) (β : elimInr dep) (z : ℤ) :
    rangeWittVector p c D n β z ∈ F.G fun w => w β ≤ 2 * p ^ (D + β.1.2) ∧ ∀ β' ≠ β, w β' = 0 := by
  have hR : AddCommMonoidData fun (m : ℕ) (w : elimInr dep → ℕ) => w β ≤ m ∧ ∀ β' ≠ β, w β' = 0 :=
    ⟨⟨le_rfl, fun _ _ => rfl⟩, fun _ _ _ _ h₁ h₂ => ⟨Nat.add_le_add h₁.1 h₂.1, fun β' hβ' => by
      simp [h₁.2 β' hβ', h₂.2 β' hβ']⟩⟩
  refine F.mono (fun w hw => ⟨hw.1.trans (rangeLePow_5 D β.1.2), hw.2⟩)
    (F.prodMemDep_2 hR _ fun i _ => ?_)
  refine wittVectorMemN hc.zero (fun s => ?_) _ _
  rcases lt_or_ge s (p ^ (β.1.2 + 1)) with hs | hs
  · refine F.mono (fun w hw => ?_) (h.comapLinearMap β i s)
    subst hw
    exact ⟨by rw [Pi.single_eq_same]; exact Nat.mul_le_mul_right _ hs.le,
      fun β' hβ' => Pi.single_eq_of_ne hβ' _⟩
  · rw [pow_eq_zero_of_le hs (h.nil β i)]; exact zero_mem _

omit [Fintype ι] in
theorem FamElimInrDepNilData.rangeIdentity_47 (h : FamElimInrDepNilData p F D n) (hc : WittVectorRangeCoeffToZModData p c) (β : elimInr dep) (z : ℤ) {M : ℕ}
    (hM : D + β.1.2 + 1 ≤ M) :
    (∏ i ∈ Finset.range M, rangeCoeff_3 c (β.1.2 + 1) (z : WittVector p A) (n β i)) * rangeWittVector p c D n β z =
      ∏ k ∈ Finset.range (β.1.2 + 1), rangeCoeff_3 c (β.1.2 + 1) (z : WittVector p A) (n β (D + k)) := by
  have hinv : (∏ i ∈ Finset.range D, rangeCoeff_3 c (β.1.2 + 1) (z : WittVector p A) (n β i)) *
      rangeWittVector p c D n β z = 1 := by
    rw [rangeWittVector, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by
      rw [Int.cast_neg]; exact mulEqOne_36 hc (valueEqZero_53 K) (h.nil β i) _
  rw [← Finset.prod_subset (Finset.range_mono (by omega : D + (β.1.2 + 1) ≤ M)) fun i _ hi => ?_,
    Finset.prod_range_add, mul_right_comm, hinv, one_mul]
  rw [Finset.mem_range, not_lt] at hi
  have h0 : n β i = 0 := by simpa using h.zModEqZero β (i := i) (k := 0) (by omega)
  rw [h0, oneIdentity_47 hc.zero]

omit [Fintype ι] in
theorem FamElimInrDepNilData.coeffEqRange_5 (h : FamElimInrDepNilData p F D n) (hc : WittVectorRangeCoeffToZModData p c) (β : elimInr dep) :
    ∃ f : Polynomial K, f.coeff 0 = 1 ∧ ∏ k ∈ Finset.range (β.1.2 + 1),
      rangeCoeff_3 c (β.1.2 + 1) (((p : ℤ) ^ β.1.2 : ℤ) : WittVector p A) (n β (D + k)) =
        Polynomial.aeval (n β D ^ p ^ β.1.2) f := by
  refine ⟨∑ i ∈ Finset.range (p ^ (β.1.2 + 1)), Polynomial.C (c i : K) * Polynomial.X ^ i, ?_, ?_⟩
  · rw [Polynomial.coeff_zero_eq_eval_zero]
    simpa [Polynomial.eval_finsetSum] using
      iccLePow (S := K) hc.zero (powNeZero_4 (p := p) (β.1.2 + 1))
  rw [Finset.prod_eq_single_of_mem 0 (by simp) fun k _ hk => ?_,
    wittVectorEqRange K hc.zero (Nat.lt_succ_self _)]
  · simp
  rw [wittVectorEqRange K hc.zero (Nat.lt_succ_self _),
    h.zModEqZero β (i := D + k) (k := β.1.2) (by omega)]
  exact iccLePow hc.zero (powNeZero_4 _)

variable (p) in
def shift (D : ℕ) : ProjectiveVarietiesCondition dep →+ (elimInr dep → ℕ) where
  toFun s β := p ^ D * s β
  map_zero' := funext fun _ => by simp
  map_add' s s' := funext fun _ => by simp [mul_add]

variable (dep) in
def mvPolynomialLeCard : Finset (Σ _ : elimInr dep, ℕ) := Finset.univ.sigma fun β => Finset.range (β.1.2 + 1)

omit [DecidableEq ι] in
theorem liftIff_2 {a : Σ _ : elimInr dep, ℕ} : a ∈ mvPolynomialLeCard dep ↔ a.2 ≤ a.1.1.2 := by
  rw [mvPolynomialLeCard, Finset.mem_sigma, Finset.mem_range, Nat.lt_add_one_iff]
  exact and_iff_right (Finset.mem_univ _)

variable (p c) in
def charPIsLocalRing (D : ℕ) (n : elimInr dep → ℕ → A) : idealMvPowerSeries A dep :=
  ∏ a ∈ mvPolynomialLeCard dep, cardEqAlgebraMap p dep c a.1.1.1 (dep a.1.1.1 - 1 - a.2) (n a.1 (D + (a.1.1.2 - a.2)))

omit [Fact p.Prime] [Fintype ι] [CharP K p] in
theorem FamElimInrDepNilData.addMemComapSubmodule (h : FamElimInrDepNilData p F D n) (β : elimInr dep) (e : ℕ) :
    n β (D + e) ∈ (F.comapSubmodule (shift p D)).G (· = Finsupp.single β (p ^ e)) := by
  refine F.mono (fun w hw => ⟨_, rfl, hw.trans (funext fun γ => ?_)⟩) (h.mem β (D + e))
  by_cases hγ : γ = β <;> simp [shift, hγ, pow_add]

omit [Fintype ι] [CharP K p] in
theorem FamElimInrDepNilData.addMemComapSubmodule_2 (h : FamElimInrDepNilData p F D n) (β : elimInr dep) {k : ℕ} (hk : k ≤ β.1.2) :
    n β (D + (β.1.2 - k)) ∈
      (F.comapSubmodule (shift p D)).G (DepCondition p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - k)))) :=
  (F.comapSubmodule _).mono (fun _ hs => by rw [hs]; exact depConditionSingle β hk) (h.addMemComapSubmodule β _)

omit [Fintype ι] [CharP K p] in
theorem FamElimInrDepNilData.nil' (h : FamElimInrDepNilData p F D n) (β : elimInr dep) (i : ℕ) : n β i ^ p ^ dep β.1.1 = 0 :=
  pow_eq_zero_of_le (Nat.pow_le_pow_right (Fact.out : p.Prime).pos β.2) (h.nil β i)

theorem FamElimInrDepNilData.nilInProof (h : FamElimInrDepNilData p F D n) (hc : WittVectorRangeCoeffToZModData p c) : DepConstantCoeffDepData p (charPIsLocalRing p c D n) :=
  prodMembership_3 _ fun a _ => depInProof_39 hc (valueEqZero_53 K) _ _ (h.nil' a.1 _)

theorem FamElimInrDepNilData.comapSubmoduleBound_7 (h : FamElimInrDepNilData p F D n) (u : ι → ℕ) :
    submoduleInProof_113 p K (charPIsLocalRing p c D n) u ≤ (F.comapSubmodule (shift p D)).G (DepCondition p u) := by
  have hg : (F.comapSubmodule (shift p D)).IsLocalRingIdealCondition (fun I => DepCondition p (mapDomainEqDegree p I)) (charPIsLocalRing p c D n) :=
    FamImpl.IsLocalRingIdealCondition.inlMemInr (depGt_3 depConditionDep) _
      fun a ha => depInProof_45 (valueEqZero_53 K) depConditionDep (h.addMemComapSubmodule_2 a.1 (liftIff_2.1 ha))
  rw [submoduleInProof_113, Submodule.span_le]
  rintro _ ⟨I, rfl, rfl⟩
  exact hg I

theorem FamElimInrDepNilData.depEqElimInr (h : FamElimInrDepNilData p F D n) (hc : WittVectorRangeCoeffToZModData p c) (z : ι → ℤ) :
    ev A dep (wittVector_2 p A z) (charPIsLocalRing p c D n) =
      ∏ β : elimInr dep, ∏ k ∈ Finset.range (β.1.2 + 1),
        rangeCoeff_3 c (β.1.2 + 1) (z β.1.1 : WittVector p A) (n β (D + k)) := by
  rw [charPIsLocalRing, map_prod, mvPolynomialLeCard, Finset.prod_sigma]
  refine Finset.prod_congr rfl fun β _ => ?_
  rw [← Finset.prod_range_reflect
    (fun k => rangeCoeff_3 c (β.1.2 + 1) (z β.1.1 : WittVector p A) (n β (D + k)))]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [depIdentity_16 (valueEqZero_53 K), outPrimeEq hc.zero β.2 _ (h.nil β _), Nat.add_sub_cancel]

theorem FamElimInrDepNilData.coeffMemComapSubmodule (h : FamElimInrDepNilData p F D n) (hc : WittVectorRangeCoeffToZModData p c) (β : elimInr dep) (hl : 0 < dep β.1.1) :
    (charPIsLocalRing p c D n).coeff (Finsupp.single (inrGt_3 β.1.1 0 hl) (p ^ (dep β.1.1 - 1 - β.1.2))) - n β D ∈
      (F.comapSubmodule (shift p D)).G (DepConditionDegreeCondition p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - β.1.2)))) := by
  have hm : (⟨β, β.1.2⟩ : Σ _ : elimInr dep, ℕ) ∈ mvPolynomialLeCard dep := liftIff_2.2 le_rfl
  have key : (charPIsLocalRing p c D n).coeff _ - _ ∈ _ :=
    depMemSingle hc (valueEqZero_53 K) depConditionDep mapAddAddLeAdd (mvPolynomialLeCard dep) (L := fun a => a.1.1.1)
      (e := fun a => dep a.1.1.1 - 1 - a.2) (ν := fun a => n a.1 (D + (a.1.1.2 - a.2)))
      (fun a ha => h.addMemComapSubmodule_2 a.1 (liftIff_2.1 ha)) (fun a _ => h.nil' a.1 _) hl
      (dep β.1.1 - 1 - β.1.2)
  rw [← Finset.add_sum_erase _ _ hm, ← sub_sub] at key
  have := (Submodule.sub_mem_iff_left _ (Submodule.sum_mem _ ?_)).1 key
  · convert this using 3; simp
  rintro ⟨γ, k⟩ ha
  obtain ⟨hNeInProof, hk⟩ := Finset.mem_erase.1 ha
  have hk : k ≤ γ.1.2 := liftIff_2.1 hk
  dsimp only
  split_ifs with hMulMembership_2
  · obtain ⟨hl', he⟩ : γ.1.1 = β.1.1 ∧ dep γ.1.1 - 1 - k = dep β.1.1 - 1 - β.1.2 := hMulMembership_2
    have hkj : k = β.1.2 := by have := γ.2; have := β.2; have := congrArg dep hl'; omega
    have hpos : γ.1.2 - k ≠ 0 := fun h0 => hNeInProof (by
      obtain rfl : γ = β := Subtype.ext (Prod.ext hl' (by omega))
      rw [hkj])
    refine (F.comapSubmodule _).mono (fun s hs => ?_) (h.addMemComapSubmodule γ _)
    rw [hs, DepConditionDegreeCondition, Finsupp.degree_single, ← he, ← hl']
    exact ⟨depConditionSingle γ hk, Nat.one_lt_pow hpos (Fact.out : p.Prime).one_lt⟩
  · exact zero_mem _

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ProdEqOneDepTheory
