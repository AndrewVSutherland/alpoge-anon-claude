module
public import P.VarietiesOverNumberFields.RegularFunctions.ArithmeticCondition2
public import P.VarietiesOverNumberFields.RegularFunctions.LocalRing

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.ArithmeticCondition_531
open AlgebraicGeometry NumberField TopologicalSpace Arithmetic.V.SchemeSetting Arithmetic.V.EffectiveForm Arithmetic.CompleteVarieties.Variety

variable {k : Type} [Field k] {V : Variety k}

private theorem oneNeZeroMapOne_2 (x : V.X) : IsUnitAt x (1 : V.K) :=
  ⟨one_ne_zero, ⟨1, map_one _⟩, by rw [inv_one]; exact ⟨1, map_one _⟩⟩

private theorem powZeroPowSucc {x : V.X} {u : V.K} (hu : IsUnitAt x u) : ∀ m : ℕ, IsUnitAt x (u ^ m)
  | 0 => by rw [pow_zero]; exact oneNeZeroMapOne_2 x
  | m + 1 => by rw [pow_succ]; exact (powZeroPowSucc hu m).mul hu

private theorem ofNatOfNatEqNatCast {x : V.X} {u : V.K} (hu : IsUnitAt x u) : ∀ m : ℤ, IsUnitAt x (u ^ m)
  | .ofNat m => by rw [Int.ofNat_eq_natCast, zpow_natCast]; exact powZeroPowSucc hu m
  | .negSucc m => by rw [zpow_negSucc]; exact (powZeroPowSucc hu (m + 1)).fderivIdentity

private theorem prodMembership_13 {x : V.X} {ι : Type} (s : Finset ι) (u : ι → V.K)
    (hu : ∀ a ∈ s, IsUnitAt x (u a)) :
    IsUnitAt x (∏ a ∈ s, u a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact oneNeZeroMapOne_2 x
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hu a (Finset.mem_insert_self a s)).mul
      (ih fun b hb => hu b (Finset.mem_insert_of_mem hb))

section Values
variable {F : Type} [Field F] [Algebra k F] (P : V.Point F)

private theorem valueEqOne : P.value 1 = 1 := by
  rw [← map_one (algebraMap k V.K), Point.schemeIdentity, map_one]

private theorem valueIdentity_5 {u : V.K} (hu : IsUnitAt P.pt u) :
    ∀ m : ℕ, P.value (u ^ m) = P.value u ^ m
  | 0 => by rw [pow_zero, pow_zero, valueEqOne]
  | m + 1 => by
    rw [pow_succ, pow_succ, P.mulDistinct (powZeroPowSucc hu m).2.1 hu.2.1, valueIdentity_5 hu m]

private theorem valueIdentity_70 {u : V.K} (hu : IsUnitAt P.pt u) :
    ∀ m : ℤ, P.value (u ^ m) = P.value u ^ m
  | .ofNat m => by rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, valueIdentity_5 P hu]
  | .negSucc m => by
    rw [zpow_negSucc, zpow_negSucc, P.valueIdentity_6 (powZeroPowSucc hu (m + 1)), valueIdentity_5 P hu]

private theorem valueIdentity_46 {ι : Type} (s : Finset ι) (u : ι → V.K)
    (hu : ∀ a ∈ s, IsUnitAt P.pt (u a)) :
    P.value (∏ a ∈ s, u a) = ∏ a ∈ s, P.value (u a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, valueEqOne]
  | insert a s ha ih =>
    have hs : ∀ b ∈ s, IsUnitAt P.pt (u b) := fun b hb => hu b (Finset.mem_insert_of_mem hb)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      P.mulDistinct (hu a (Finset.mem_insert_self a s)).2.1 (prodMembership_13 s u hs).2.1, ih hs]

private theorem regAtEqMvPolynomial {σ : Type} (τ : σ → V.K) (hτ : ∀ j, RegAt P.pt (τ j))
    (H : MvPolynomial σ ℤ) :
    RegAt P.pt (MvPolynomial.aeval τ H) ∧
      P.value (MvPolynomial.aeval τ H) = MvPolynomial.aeval (P.value ∘ τ) H := by
  induction H using MvPolynomial.induction_on with
  | C m =>
    have hm : MvPolynomial.aeval τ (MvPolynomial.C m) = algebraMap k V.K (m : k) := by simp
    rw [hm]
    refine ⟨regAtAlgebraMap _ _, ?_⟩
    rw [Point.schemeIdentity]
    simp
  | add p q hp hq =>
    rw [map_add, map_add]
    exact ⟨(localRingImpl P.pt).add_mem hp.1 hq.1, by rw [P.valueIdentity_2 hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p j hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact ⟨(localRingImpl P.pt).mul_mem hp.1 (hτ j), by rw [P.mulDistinct hp.1 (hτ j), hp.2]; rfl⟩

end Values

section Norms
variable (hL : NumberFieldPlaceCondition) {F : Type} [Field F] [NumberField F] (w : Place F)
include hL

private theorem normPos {x : F} (hx : x ≠ 0) : 0 < w.norm x :=
  lt_of_le_of_ne ((hL F).1 w x x).2.2.1 (fun h => hx (((hL F).1 w x x).2.2.2.1.1 h.symm))

private theorem logIdentity_219 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.log (w.norm (x * y)) = Real.log (w.norm x) + Real.log (w.norm y) := by
  rw [((hL F).1 w x y).1, Real.log_mul (normPos hL w hx).ne' (normPos hL w hy).ne']

private theorem logEqZero_16 : Real.log (w.norm 1) = 0 := by
  have h := logIdentity_219 hL w (one_ne_zero (α := F)) one_ne_zero
  rw [mul_one] at h
  linarith

private theorem logIdentity_188 {x : F} (hx : x ≠ 0) :
    ∀ m : ℕ, Real.log (w.norm (x ^ m)) = m * Real.log (w.norm x)
  | 0 => by rw [pow_zero, logEqZero_16 hL w]; simp
  | m + 1 => by
    rw [pow_succ, logIdentity_219 hL w (pow_ne_zero m hx) hx, logIdentity_188 hx m]
    push_cast
    ring

private theorem logIdentity_200 {x : F} (hx : x ≠ 0) :
    ∀ m : ℤ, Real.log (w.norm (x ^ m)) = m * Real.log (w.norm x)
  | .ofNat m => by rw [Int.ofNat_eq_natCast, zpow_natCast, logIdentity_188 hL w hx]; simp
  | .negSucc m => by
    rw [zpow_negSucc, ((hL F).1 w (x ^ (m + 1)) 1).2.1, Real.log_inv, logIdentity_188 hL w hx,
      Int.cast_negSucc]
    push_cast
    ring

private theorem logIdentity_187 {ι : Type} (s : Finset ι) (x : ι → F) (hx : ∀ a ∈ s, x a ≠ 0) :
    Real.log (w.norm (∏ a ∈ s, x a)) = ∑ a ∈ s, Real.log (w.norm (x a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, logEqZero_16 hL w]
  | insert a s ha ih =>
    have hs : ∀ b ∈ s, x b ≠ 0 := fun b hb => hx b (Finset.mem_insert_of_mem hb)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      logIdentity_219 hL w (hx a (Finset.mem_insert_self a s)) (Finset.prod_ne_zero_iff.2 hs), ih hs]

private theorem logNonneg_62 (N : ℕ+) : 0 ≤ Real.log (w.bound N) :=
  Real.log_nonneg ((hL F).2.1 w N 1).1

private theorem logIdentity_127 (N N' : ℕ+) :
    Real.log (w.bound (N * N')) = Real.log (w.bound N) + Real.log (w.bound N') := by
  have h1 := ((hL F).2.1 w N N').1
  have h2 := ((hL F).2.1 w N' N).1
  rw [((hL F).2.1 w N N').2.1, Real.log_mul (by linarith) (by linarith)]

private theorem logNonpos : Real.log (w.bound 1) = 0 := by
  have h := logIdentity_127 hL w 1 1
  rw [mul_one] at h
  linarith

private theorem logIdentity_53 (N : ℕ+) :
    ∀ m : ℕ, Real.log (w.bound (N ^ m)) = m * Real.log (w.bound N)
  | 0 => by rw [pow_zero, logNonpos hL w]; simp
  | m + 1 => by
    rw [pow_succ, logIdentity_127 hL w, logIdentity_53 N m]
    push_cast
    ring

private theorem logIdentity_155 {ι : Type} (s : Finset ι) (N : ι → ℕ+) :
    Real.log (w.bound (∏ a ∈ s, N a)) = ∑ a ∈ s, Real.log (w.bound (N a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, logNonpos hL w]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, logIdentity_127 hL w, ih]

end Norms

private theorem mvPolynomialBoundedDegree (e : ℕ) (σ : Type) [Finite σ] :
    {H : MvPolynomial σ ℤ | Bounded e H}.Finite := by
  classical
  let φ : MvPolynomial σ ℤ → (σ → Fin (e + 1)) → ℤ := fun H m =>
    H.coeff (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ))
  have hsupp : ∀ H : MvPolynomial σ ℤ, Bounded e H → ∀ m ∈ H.support, ∀ i, m i ≤ e :=
    fun H hH m hm i => (MvPolynomial.monomial_le_degreeOf i hm).trans
      ((MvPolynomial.degreeOf_le_totalDegree H i).trans hH.1)
  have hcoeff : ∀ H : MvPolynomial σ ℤ, Bounded e H → ∀ m, (H.coeff m).natAbs ≤ 2 ^ e := by
    intro H hH m
    by_cases hm : m ∈ H.support
    · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _)
        hm).trans hH.2
    · rw [MvPolynomial.notMem_support_iff.1 hm]
      simp
  refine Set.Finite.of_finite_image (f := φ) ?_ ?_
  · refine (Set.Finite.pi (t := fun _ => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e))
      fun _ => Set.finite_Icc _ _).subset ?_
    rintro _ ⟨H, hH, rfl⟩ m _
    have h1 := hcoeff H hH (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ))
    have h2 : |φ H m| ≤ 2 ^ e := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast h1
    exact abs_le.1 h2
  · intro H hH H' hHImpl h
    ext m
    by_cases hm : ∀ i, m i ≤ e
    · have := congrFun h (fun i => ⟨m i, Nat.lt_succ_of_le (hm i)⟩)
      simpa [φ] using this
    · push Not at hm
      obtain ⟨i, hi⟩ := hm
      rw [MvPolynomial.notMem_support_iff.1 (fun h' => absurd (hsupp H hH m h' i) (not_le.2 hi)),
        MvPolynomial.notMem_support_iff.1 (fun h' => absurd (hsupp H' hHImpl m h' i) (not_le.2 hi))]

private theorem mvPolynomialNeZero [NumberField k] {n : ℕ} {τ : Fin n → V.K}
    (hτ : AlgebraicIndependent ℚ τ)
    {H : MvPolynomial (Fin n) ℤ} (hH : H ≠ 0) : MvPolynomial.aeval τ H ≠ 0 := by
  rw [← MvPolynomial.aeval_map_algebraMap ℚ]
  intro h
  apply hH
  have h2 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 := hτ (h.trans (map_zero _).symm)
  exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (h2.trans (map_zero _).symm)

private theorem exists_isMaxOrderIndexSet [NumberField k] {q s : ℕ} (𝒜 : V.Atlas q s) {F : Type} [Field F]
    [NumberField F] [Algebra k F] (P : V.Point F) (hP : ∀ i, P.pt ∈ (𝒜.U i).1) (w : Place F) :
    ∃ i, 𝒜.IsMaxOrderIndexSet P w i := by
  let M : Fin (q + 1) → ℝ := fun i => Finset.univ.fold max 1 fun j => w.norm (P.value (𝒜.t i j))
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ M Finset.univ_nonempty
  refine ⟨i, hP i, fun i' _ B hB hbdImpl j => ?_⟩
  have h1 : M i' ≤ B := (Finset.fold_max_le B).2 ⟨hB, fun j _ => hbdImpl j⟩
  exact ((Finset.le_fold_max _).2 (Or.inr ⟨j, Finset.mem_univ j, le_rfl⟩)).trans
    ((hi i' (Finset.mem_univ _)).trans h1)

private theorem algOfSize {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right two_pos h)⟩, hz⟩

private theorem regAt_9 {ι : Type} [Fintype ι] (D : ι → V.Divisor) (n : ι → ℤ)
    (f : V.K) (hreg : ∀ x, RegAt x (f * ∏ a, (D a).eqn x ^ n a)) (U : V.X.affineOpens)
    (h : ι → V.K)
    (hh : ∀ a, (D a).EqnCondition_3 U (h a)) : ∀ x ∈ U.1, RegAt x (f * ∏ a, h a ^ n a) := by
  intro x hx
  have hsplit : f * ∏ a, h a ^ n a =
      (f * ∏ a, (D a).eqn x ^ n a) * ∏ a, (h a / (D a).eqn x) ^ n a := by
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← mul_zpow]
    congr 1
    field_simp [(D a).eqnNeZero x]
  rw [hsplit]
  exact (localRingImpl x).mul_mem (hreg x)
    (prodMembership_13 _ _ fun a _ => ofNatOfNatEqNatCast (hh a x hx) (n a)).2.1

private theorem existsClosedsMvPolynomial [NumberField k] (hU : ClosedsSupportIdentityCondition) {q s : ℕ} (𝒜 : V.Atlas q s)
    (hNeInProof : ∀ i, ∃ x, x ∈ (𝒜.U i).1) (e : ℕ) {ι : Type} [Finite ι] (D : ι → V.Divisor) (f : V.K)
    (hf : f ≠ 0) : ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ x ∉ Z, (∀ i, x ∈ (𝒜.U i).1) ∧ IsUnitAt x f ∧
      (∀ a, x ∉ (D a).supportIdentity_2) ∧ ∀ H : MvPolynomial (Fin V.dim) ℤ, H ≠ 0 → Bounded e H →
        IsUnitAt x (MvPolynomial.aeval 𝒜.τ H) := by
  obtain ⟨h1, h2, h3⟩ := hU k V
  let Φ : Set V.K := insert f ((fun H => MvPolynomial.aeval 𝒜.τ H) '' {H | H ≠ 0 ∧ Bounded e H})
  have hΦ : Φ.Finite := (((mvPolynomialBoundedDegree e (Fin V.dim)).subset fun H hH => hH.2).image _).insert f
  have h0 : (0 : V.K) ∉ Φ := by
    rintro (h | ⟨H, hH, h⟩)
    · exact hf h.symm
    · exact mvPolynomialNeZero 𝒜.independent hH.1 h
  obtain ⟨Z₁, dependsOnInProof_15, hZpowNegSucc⟩ := h1 Φ hΦ h0
  choose Z₂ hZNotMemLattice zpowNegSucc using fun a => h2 (D a)
  let Z₃ : Closeds V.X := ⟨(⋂ i, ((𝒜.U i).1 : Set V.X))ᶜ,
    (isOpen_iInter_of_finite fun i => (𝒜.U i).1.isOpen).isClosed_compl⟩
  have hDerivativeIdentity_11 : Z₃ ≠ ⊤ := by
    intro h
    have hg : genericPoint V.X ∈ Z₃ := by rw [h]; exact trivial
    exact hg (Set.mem_iInter.2 fun i => genericPoint_mem (hNeInProof i).choose_spec)
  obtain ⟨Z, hZImpl, hle⟩ := h3 (Option (Option ι)) (fun o => o.elim Z₁ fun o' => o'.elim Z₃ Z₂) (by
    rintro (_ | _ | a)
    exacts [dependsOnInProof_15, hDerivativeIdentity_11, hZNotMemLattice a])
  refine ⟨Z, hZImpl, fun x hx => ⟨?_, ?_, ?_, ?_⟩⟩
  · have hValuationEqBy_5 : x ∉ Z₃ := fun h => hx (hle (some none) h)
    exact Set.mem_iInter.1 (not_not.1 hValuationEqBy_5)
  · exact hZpowNegSucc x (fun h => hx (hle none h)) f (Set.mem_insert f _)
  · exact fun a h => hx (hle (some (some a)) (zpowNegSucc a h))
  · exact fun H hH hb => hZpowNegSucc x (fun h => hx (hle none h)) _
      (Set.mem_insert_of_mem f ⟨H, ⟨hH, hb⟩, rfl⟩)

end Arithmetic.CompleteVarieties.ArithmeticCondition_531

namespace Arithmetic.CompleteVarieties
open NumberField Arithmetic.V.SchemeSetting Arithmetic.V.EffectiveForm Variety ArithmeticCondition_531

theorem independentInProof : ArithmeticCondition_531 := by
  intro hL isIntegralInProof_181 finrankInProof_22 finrankInProof_27 finrankInProof_25 finrankInProof_26 G finrankInProof_28 k _ _ V ι _ D l n f hl hf hreg
  obtain ⟨q, s, 𝒜, hNeInProof, heq⟩ := isIntegralInProof_181 k V ι D
  choose h hh using heq
  obtain ⟨g, hg⟩ : ∃ g, 𝒜.CardNatAbsCondition g := by
    choose valuationLtIsAlgebraic hgs using fun i j => (finrankInProof_22 k V 𝒜.τ 𝒜.independent).1 (𝒜.t i j)
    refine ⟨q + s + ∑ i, ∑ j, valuationLtIsAlgebraic i j, Nat.le_add_right _ _, fun i j => algOfSize ?_ (hgs i j)⟩
    have h1 : valuationLtIsAlgebraic i j ≤ ∑ j, valuationLtIsAlgebraic i j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have h2 : ∑ j, valuationLtIsAlgebraic i j ≤ ∑ i, ∑ j, valuationLtIsAlgebraic i j :=
      Finset.single_le_sum (f := fun i => ∑ j, valuationLtIsAlgebraic i j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    omega
  have hmem : ∀ i, f * ∏ a, h a i ^ n a ∈ Algebra.adjoin k (Set.range (𝒜.t i)) := fun i =>
    ((𝒜.coordinates i) _).1
      (regAt_9 D n f hreg (𝒜.U i) (fun a => h a i) fun a => hh a i)
  choose N₁ hN₁ using fun i => finrankInProof_27 k V (Fin s) (𝒜.t i) _ (hmem i) (factorial (G g))
  choose N₂ hN₂ using fun a i =>
    finrankInProof_25 k V (D a) (l a) (𝒜.U i) (h a i) s (𝒜.t i) (hl a) (hh a i) (𝒜.coordinates i)
      (factorial (G g))
  obtain ⟨Z, hZImpl, hZp⟩ := existsClosedsMvPolynomial finrankInProof_26 𝒜 hNeInProof (G g) D f hf
  refine ⟨Z, ∏ i, (N₁ i * ∏ a, N₂ a i ^ (n a).natAbs), hZImpl, ?_⟩
  intro F _ _ _ P w hP
  obtain ⟨hPU, hPf, hPs, coeffInProof_61⟩ := hZp P.pt hP
  have hRegAtEqSubsetAdjoin : ∀ i j, RegAt P.pt (𝒜.t i j) := fun i j =>
    ((𝒜.coordinates i) (𝒜.t i j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) P.pt (hPU i)
  rcases finrankInProof_28 g k V q s 𝒜 hg F P hPU with ⟨H, hH0, boundedDegree_138, cardFinset⟩ | hb
  · exfalso
    have hvImpl := (regAtEqMvPolynomial P 𝒜.τ (fun j => hRegAtEqSubsetAdjoin 0 (𝒜.base j)) H).2
    rw [cardFinset] at hvImpl
    exact (P.valueIff.2 (coeffInProof_61 H hH0 boundedDegree_138)) hvImpl
  obtain ⟨i, hi⟩ := exists_isMaxOrderIndexSet 𝒜 P hPU w
  have hbdImpl := hb w i hi
  have h1 := (hN₁ i F P w (hRegAtEqSubsetAdjoin i) hbdImpl).2
  have h2 : ∀ a, |l a F P w + Real.log (w.norm (P.value (h a i)))| ≤ Real.log (w.bound (N₂ a i)) :=
    fun a => hN₂ a i F P w (hPU i) (hPs a) hbdImpl
  have hu : ∀ a, IsUnitAt P.pt (h a i) := fun a => by
    have he : IsUnitAt P.pt ((D a).eqn P.pt) := not_not.1 (hPs a)
    have := (hh a i P.pt (hPU i)).mul he
    rwa [div_mul_cancel₀ _ ((D a).eqnNeZero P.pt)] at this
  have hne' : ∀ a, P.value (h a i) ≠ 0 := fun a => P.valueIff.2 (hu a)
  have rEqZero : P.value f ≠ 0 := P.valueIff.2 hPf
  have hvalImpl : P.value (f * ∏ a, h a i ^ n a) = P.value f * ∏ a, P.value (h a i) ^ n a := by
    rw [P.mulDistinct hPf.2.1 (prodMembership_13 _ _ fun a _ => ofNatOfNatEqNatCast (hu a) (n a)).2.1,
      valueIdentity_46 P _ _ fun a _ => ofNatOfNatEqNatCast (hu a) (n a)]
    exact congrArg _ (Finset.prod_congr rfl fun a _ => valueIdentity_70 P (hu a) (n a))
  have differentiableOnEqExp : Real.log (w.norm (P.value (f * ∏ a, h a i ^ n a))) =
      Real.log (w.norm (P.value f)) + ∑ a, (n a : ℝ) * Real.log (w.norm (P.value (h a i))) := by
    rw [hvalImpl, logIdentity_219 hL w rEqZero (Finset.prod_ne_zero_iff.2 fun a _ => zpow_ne_zero _ (hne' a)),
      logIdentity_187 hL w _ _ fun a _ => zpow_ne_zero _ (hne' a)]
    exact congrArg _ (Finset.sum_congr rfl fun a _ => logIdentity_200 hL w (hne' a) (n a))
  have hF : Real.log (w.norm (P.value (f * ∏ a, h a i ^ n a))) ≤ Real.log (w.bound (N₁ i)) := by
    refine Real.log_le_log (normPos hL w ?_) h1
    rw [hvalImpl]
    exact mul_ne_zero rEqZero (Finset.prod_ne_zero_iff.2 fun a _ => zpow_ne_zero _ (hne' a))
  have htermImpl : ∀ a, -((n a : ℝ) * Real.log (w.norm (P.value (h a i)))) ≤
      (n a : ℝ) * l a F P w + ((n a).natAbs : ℝ) * Real.log (w.bound (N₂ a i)) := by
    intro a
    have habs : -((n a : ℝ) * (l a F P w + Real.log (w.norm (P.value (h a i))))) ≤
        ((n a).natAbs : ℝ) * Real.log (w.bound (N₂ a i)) := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul, Nat.cast_natAbs, Int.cast_abs]
      exact mul_le_mul_of_nonneg_left (h2 a) (abs_nonneg _)
    linarith
  have hN : Real.log (w.bound (N₁ i)) + ∑ a, ((n a).natAbs : ℝ) * Real.log (w.bound (N₂ a i)) ≤
      Real.log (w.bound (∏ i, (N₁ i * ∏ a, N₂ a i ^ (n a).natAbs))) := by
    have hi' : Real.log (w.bound (N₁ i)) + ∑ a, ((n a).natAbs : ℝ) * Real.log (w.bound (N₂ a i)) =
        Real.log (w.bound (N₁ i * ∏ a, N₂ a i ^ (n a).natAbs)) := by
      rw [logIdentity_127 hL w, logIdentity_155 hL w]
      exact congrArg _ (Finset.sum_congr rfl fun a _ => (logIdentity_53 hL w _ _).symm)
    rw [hi', logIdentity_155 hL w]
    exact Finset.single_le_sum
      (f := fun i => Real.log (w.bound (N₁ i * ∏ a, N₂ a i ^ (n a).natAbs)))
      (fun _ _ => logNonneg_62 hL w _) (Finset.mem_univ i)
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => htermImpl a
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib] at hsum
  linarith

end Arithmetic.CompleteVarieties
