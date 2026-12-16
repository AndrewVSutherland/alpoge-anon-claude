import P.PointedCurveHeights.CellHeightBounds.MaximalCells

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace Arithmetic.MilnorWood.GenusImpl.CellHeightBounds.SupportCompEqIsPWOSupportTheory
open NormalForms

def tagInProof {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) : R⸨X⸩ →+* S⸨X⸩ where
  toFun x := x.map ρ
  map_one' := HahnSeries.map_one ρ.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul ρ.toNonUnitalRingHom
  map_zero' := HahnSeries.map_zero ρ.toAddMonoidHom.toZeroHom
  map_add' _ _ := HahnSeries.map_add ρ.toAddMonoidHom

theorem tagIdentity_4 {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) (x : R⸨X⸩) :
    tagInProof ρ x = x.map ρ := rfl

theorem tagEqCoeff_2 {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) (x : R⸨X⸩) (n : ℤ) :
    (tagInProof ρ x).coeff n = ρ (x.coeff n) := rfl

variable {L : Type} [Field L] (O : ValuationSubring L)

open Classical in
def coeffIsPWOSupport (y : L⸨X⸩) : O⸨X⸩ where
  coeff n := if h : y.coeff n ∈ O then ⟨y.coeff n, h⟩ else 0
  isPWO_support' := y.isPWO_support.mono (by
    intro n hn
    simp only [Function.mem_support, ne_eq] at hn ⊢
    intro h0
    apply hn
    simp [h0]
    rfl)

theorem coeffIdentity_280 {y : L⸨X⸩} {n : ℤ} (h : y.coeff n ∈ O) : (coeffIsPWOSupport O y).coeff n = ⟨y.coeff n, h⟩ := by
  simp [coeffIsPWOSupport, h]

theorem tagEqY {y : L⸨X⸩} (h : ∀ n, y.coeff n ∈ O) : tagInProof O.subtype (coeffIsPWOSupport O y) = y := by
  ext n
  rw [tagEqCoeff_2, coeffIdentity_280 O (h n)]
  rfl

theorem injectiveTag : Function.Injective (tagInProof O.subtype) := by
  intro x y hxy
  ext n
  have := congrArg (fun w : L⸨X⸩ => w.coeff n) hxy
  simp only [tagEqCoeff_2] at this
  exact this

theorem linearMapIffMvPolynomial {y : L⸨X⸩} : y ∈ (tagInProof O.subtype).range ↔ ∀ n, y.coeff n ∈ O := by
  constructor
  · rintro ⟨w, rfl⟩ n
    rw [tagEqCoeff_2]
    exact (w.coeff n).2
  · intro h
    exact ⟨coeffIsPWOSupport O y, tagEqY O h⟩

theorem sumIdentity_441 {M N : Type} [AddCommMonoid M] [AddCommMonoid N] (φ : M →+ N)
    (hφ : Function.Injective φ) (f : ℕ → M) : φ (∑ᶠ i, f i) = ∑ᶠ i, φ (f i) := by
  by_cases hf : (Function.support f).Finite
  · exact φ.map_finsum hf
  · have hs : Function.support (fun i => φ (f i)) = Function.support f :=
      Function.support_comp_eq φ (fun {x} => ⟨fun h => hφ (h.trans φ.map_zero.symm), fun h => h ▸ φ.map_zero⟩) f
    rw [finsum_of_infinite_support hf, finsum_of_infinite_support (hs ▸ hf), φ.map_zero]

theorem cellsRootIffMem (cells : TopIntSmulSubData) {g : ℕ} (D : MvPolynomialPolynomialConstBallData O g) (hD : D.IsAdmissibleImpl) {y : L⸨X⸩}
    (hy : y ∈ (D.map O.subtype).ring) (hyO : ∀ n, y.coeff n ∈ O) : coeffIsPWOSupport O y ∈ D.ring := by
  have fromBlocksIdentity := cells.rootIff.genusInProof
  have hDL : (D.map O.subtype).IsAdmissibleImpl := ((fromBlocksIdentity O g D hD).2.2.2.2.2.1 L O.subtype).1
  have h2 := ((fromBlocksIdentity L g (D.map O.subtype) hDL).1 y).mp hy
  refine ((fromBlocksIdentity O g D hD).1 (coeffIsPWOSupport O y)).mpr (injectiveTag O ?_)
  rw [tagEqY O hyO]
  rw [show (tagInProof O.subtype) (∑ᶠ l : ℕ, (coeffIsPWOSupport O y).coeff (-(l : ℤ)) • D.f l) =
      ∑ᶠ l : ℕ, tagInProof O.subtype ((coeffIsPWOSupport O y).coeff (-(l : ℤ)) • D.f l) from
    sumIdentity_441 (tagInProof O.subtype).toAddMonoidHom (injectiveTag O) _]
  conv_lhs => rw [h2]
  congr 1
  ext1 l
  ext n
  simp only [tagEqCoeff_2, HahnSeries.coeff_smul,
    smul_eq_mul, map_mul, coeffIdentity_280 O (hyO _)]
  rfl

theorem valuationLtOne_129 {a b : ℕ} {y z : L⸨X⸩} {F : MvPolynomial (Fin 2) L}
    (hyO : ∀ n, y.coeff n ∈ O) (hzO : ∀ n, z.coeff n ∈ O) (hF : MvPolynomialAevalCondition_4 a b y z F)
    (finsuppSingle_53 : ∀ m, m ≠ Finsupp.single 1 a → m ≠ Finsupp.single 0 b → O.valuation (F.coeff m) < 1) (n : ℤ) :
    O.valuation ((z ^ a - y ^ b).coeff n) < 1 := by
  set G := F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b with hG
  have errInProof_15 : z ^ a - y ^ b = -MvPolynomial.aeval ![y, z] G := by
    rw [hG, map_add, map_sub, hF.1, map_pow, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, zero_sub]
    ring
  have hCoeffMemSubring : ∀ d, O.valuation (G.coeff d) < 1 := by
    intro d
    by_cases hd : d ∈ G.support
    · have hw := hF.2 d hd
      have h1 : d ≠ Finsupp.single 1 a := by
        rintro rfl; simp at hw
      have h0 : d ≠ Finsupp.single 0 b := by
        rintro rfl; simp [mul_comm] at hw
      have : G.coeff d = F.coeff d := by
        simp [hG, MvPolynomial.coeff_X_pow, Ne.symm h1, Ne.symm h0]
      rw [this]; exact finsuppSingle_53 d h1 h0
    · rw [MvPolynomial.notMem_support_iff.mp hd, map_zero]; exact zero_lt_one
  have hP : ∀ d : Fin 2 →₀ ℕ, ∀ n, (∏ i : Fin 2, (![y, z] i) ^ d i).coeff n ∈ O := by
    intro d
    rw [← linearMapIffMvPolynomial]
    refine Subring.prod_mem _ fun i _ => Subring.pow_mem _ ?_ _
    fin_cases i
    · exact (linearMapIffMvPolynomial O).mpr hyO
    · exact (linearMapIffMvPolynomial O).mpr hzO
  rw [errInProof_15, HahnSeries.coeff_neg, Valuation.map_neg, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    HahnSeries.coeff_sum]
  refine Valuation.map_sum_lt _ one_ne_zero fun d _ => ?_
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
    Valuation.map_mul]
  calc O.valuation (G.coeff d) * O.valuation ((∏ i : Fin 2, (![y, z] i) ^ d i).coeff n)
      ≤ O.valuation (G.coeff d) * 1 :=
        mul_le_mul' le_rfl ((O.valuation_le_one_iff _).mpr (hP d n))
    _ < 1 := by rw [mul_one]; exact hCoeffMemSubring d

theorem primesEquivNeZero {g : ℕ} (hs : IsUnit (small g : O)) (n : ℕ) (hn : 0 < n) (hn' : n ≤ 4 * g + 1) :
    (n : ResidueField O) ≠ 0 := by
  have hdvd : n ∣ small g := Nat.dvd_factorial hn (by
    calc n ≤ 4 * g + 2 := by omega
      _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _)
  have hu : IsUnit (n : O) := isUnit_of_dvd_unit (Nat.cast_dvd_cast hdvd) hs
  have := hu.map (residue O)
  rw [map_natCast] at this
  exact this.ne_zero

theorem rangeIdentity_32 (cells : TopIntSmulSubData) {g : ℕ} (D : MvPolynomialPolynomialConstBallData O g) (hD : D.IsAdmissibleImpl) (Y : ℕ → L⸨X⸩)
    (hY : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Y j ∈ (D.map O.subtype).ring ∧ CoeffCondition_2 j (Y j))
    (hIccMembership_3 : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), ∀ n, (Y j).coeff n ∈ O)
    (F : ℕ → MvPolynomial (Fin 2) L)
    (hF : ∀ j ∈ Set.Icc (2 * g) (4 * g),
      MvPolynomialAevalCondition_4 j (j + 1) (Y j) (Y (j + 1)) (F j) ∧ (∀ m, (F j).coeff m ∈ O) ∧
        ∀ m, m ≠ Finsupp.single 1 j → m ≠ Finsupp.single 0 (j + 1) → O.valuation ((F j).coeff m) < 1) :
    ∃ Z : ℕ → (ResidueField O)⸨X⸩,
      (∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Z j ∈ (D.map (residue O)).ring ∧ CoeffCondition_2 j (Z j)) ∧
      ∀ j ∈ Set.Icc (2 * g) (4 * g), Z (j + 1) ^ j = Z j ^ (j + 1) := by
  have fromBlocksIdentity := cells.rootIff.genusInProof
  refine ⟨fun j => tagInProof (residue O) (coeffIsPWOSupport O (Y j)), fun j hj => ⟨?_, ?_⟩, fun j hj => ?_⟩
  · exact ((fromBlocksIdentity O g D hD).2.2.2.2.2.1 _ (residue O)).2.2.2.1 _ (cellsRootIffMem O cells D hD (hY j hj).1 (hIccMembership_3 j hj))
  · obtain ⟨h1, h0⟩ := (hY j hj).2
    refine ⟨?_, fun n hn => ?_⟩
    · rw [tagEqCoeff_2, coeffIdentity_280 O (hIccMembership_3 j hj _)]
      have : (⟨(Y j).coeff (-(j : ℤ)), hIccMembership_3 j hj _⟩ : O) = 1 := Subtype.ext h1
      rw [this, map_one]
    · rw [tagEqCoeff_2, coeffIdentity_280 O (hIccMembership_3 j hj _)]
      have : (⟨(Y j).coeff n, hIccMembership_3 j hj _⟩ : O) = 0 := Subtype.ext (h0 n hn)
      rw [this, map_zero]
  · have hjJImpl : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨hj.1, by have := hj.2; omega⟩
    have hj1 : j + 1 ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨by have := hj.1; omega, by have := hj.2; omega⟩
    obtain ⟨hrel, -, hsmImpl⟩ := hF j hj
    have hvImpl := valuationLtOne_129 O (hIccMembership_3 j hjJImpl) (hIccMembership_3 _ hj1) hrel hsmImpl
    rw [← sub_eq_zero, ← map_pow, ← map_pow, ← map_sub]
    ext n
    rw [tagEqCoeff_2, HahnSeries.coeff_zero, residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
    have he : tagInProof O.subtype (coeffIsPWOSupport O (Y (j + 1)) ^ j - coeffIsPWOSupport O (Y j) ^ (j + 1)) =
        Y (j + 1) ^ j - Y j ^ (j + 1) := by
      rw [map_sub, map_pow, map_pow, tagEqY O (hIccMembership_3 j hjJImpl), tagEqY O (hIccMembership_3 _ hj1)]
    have := hvImpl n
    rw [← he, tagEqCoeff_2] at this
    exact this

end Arithmetic.MilnorWood.GenusImpl.CellHeightBounds.SupportCompEqIsPWOSupportTheory
