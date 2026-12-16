import P.CurvesOverFunctionFields.LieDerivativeTraces.SubRelCondition
import P.CurvesOverFunctionFields.LieDerivativeTraces.IsUnitDet
import P.CurvesOverFunctionFields.LieDerivativeTraces.HliftFMembership
import P.CurvesOverFunctionFields.LieDerivativeTraces.Split

namespace Arithmetic.FunctionFieldCurves.VariantsImpl

open Module LieDerivativeTraces
open scoped Classical

set_option linter.unusedVariables false

section
variable {k F : Type} [Field k] [Field F] [Algebra k F] (X : Frame k F) {r : ℕ}

def addSubmonoidInProof (n : ℤ) (P : PlaceImpl k F) (z : F) (e : ℕ → F) : Prop := ∀ j : ℕ, e j ∈ X.R n (Finsupp.single P ((j : ℤ) + 1)) ∧
  ((n = 1 ∧ j = 0 ∧ e j = 0) ∨ ∀ i, prodGt X n z P (valuationSubringInProof_2 i) (e j) = if i = j then 1 else 0)

def AddSubmonoidCondition_4 (n : ℤ) (a : Derivation ℤ F F) (D : Finset (PlaceImpl k F)) (z : PlaceImpl k F → F) (N : ℕ) (q : Fin r → F)
    (τ : k) : Prop := ∃ e, (∀ P ∈ D, addSubmonoidInProof X n P (z P) (e P)) ∧ ProdGtLieSubCondition X n a D z N e q τ

variable [IrreducibleSubmoduleCondition k F]

theorem prodGtIdentity_3 (cl : CardInjectiveSupportMonomialPrimes) (co : PlaceValuationIdentityCondition_4) (X : Frame k F) {P : PlaceImpl k F} {z : F} (hz : P.valuationIdentity z = 1)
    (n i l : ℤ) : prodGt X n z P i (z ^ l * X.D z ^ n) = if i = l then 1 else 0 := by
  rw [prodGt, mul_div_assoc, div_self (zpow_ne_zero n (X.valueNeZero_19 cl.ratFunc cl.frameCondition cl.derivationCondition P hz)),
    (co k F X P z hz).2.2.1, ← (algebraMap k F).map_one, (co k F X P z hz).2.2.2.1]
  simp only [sub_eq_zero]

theorem existsAddSubmonoid_3 (cl : CardInjectiveSupportMonomialPrimes) (co : PlaceValuationIdentityCondition_4) {P : PlaceImpl k F} {z : F} (hz : P.valuationIdentity z = 1) : ∃ e, addSubmonoidInProof X 1 P z e := by
  have : ∀ j : ℕ, ∃ f, f ∈ X.R 1 (Finsupp.single P (((j + 1 : ℕ) : ℤ) + 1)) ∧
      ∀ i, prodGt X 1 z P (valuationSubringInProof_2 i) f = if i = j + 1 then 1 else 0 := fun j => by
    obtain ⟨f, f1, f2⟩ := (cl.dualInProof_7 k F X X.K {P} fun _ => z ^ valuationSubringInProof_2 (j + 1) * X.D z ^ (1 : ℤ)).2 fun q hq => by
      obtain ⟨c, rfl⟩ := cl.ratFunc_15 k F q fun Q => by simpa using (coeffIff_2 cl).1 hq Q
      have := prodGtIdentity_3 cl co X hz 1 (-1) (valuationSubringInProof_2 (j + 1))
      rw [if_neg (by rw [valuationSubringInProof_2]; omega), prodGt, zpow_one] at this
      rw [Finset.sum_singleton, mul_comm, (cl.ratFunc_13 k F X P _ 0 c).2, (co k F X P z hz).2.2.2.2.2.2.2.2.2,
        zpow_one, this, mul_zero]
    have h : ∀ l < 0, prodGt X 1 z P l f = if l = valuationSubringInProof_2 (j + 1) then 1 else 0 := fun l hl => by
      have := (mulIffProdGt X co hz 1 0 _).1 (by simpa only [zero_sub, one_mul] using f1 P (by simp)) l hl
      rwa [← prodGtIdentity X co hz, map_sub, sub_eq_zero, prodGtIdentity, prodGtIdentity, prodGtIdentity_3 cl co X hz] at this
    refine ⟨f, (coeffIff_2 cl).2 fun Q => ?_, fun i => ?_⟩
    · by_cases c : Q = P
      · subst c
        refine (mulIffProdGt X co hz 1 _ _).2 fun l hl => ?_
        rw [Finsupp.single_eq_same] at hl
        rw [h l (by omega), if_neg (by rw [valuationSubringInProof_2]; omega)]
      · simpa [Finsupp.single_eq_of_ne c] using f2 Q (by simpa using c)
    · rw [h _ (by rw [valuationSubringInProof_2]; omega)]
      simp only [valuationSubringInProof_2, neg_inj, add_left_inj, Nat.cast_inj]
  choose e e1 e2 using this
  refine ⟨fun j => j.casesOn 0 e, ?_⟩
  rintro (_ | j)
  exacts [⟨zero_mem _, Or.inl ⟨rfl, rfl, rfl⟩⟩, ⟨e1 j, Or.inr (e2 j)⟩]

theorem prodGtEqAdd (cl : CardInjectiveSupportMonomialPrimes) (co : PlaceValuationIdentityCondition_4) {n : ℤ} {z : PlaceImpl k F → F} (hz : ∀ P : PlaceImpl k F, P.valuationIdentity (z P) = 1)
    {P : PlaceImpl k F} {e : ℕ → F} (he : addSubmonoidInProof X n P (z P) e) (j : ℕ) (Q : PlaceImpl k F) (i : ℕ) :
    prodGt X n (z Q) Q (valuationSubringInProof_2 i) (e (j + 1)) = if P = Q ∧ j + 1 = i then 1 else 0 := by
  by_cases c : Q = P
  · simp [c, (he (j + 1)).2.resolve_left (by simp), eq_comm]
  · rw [if_neg fun h => c h.1.symm]
    exact (mulIffProdGt X co (hz Q) n 0 _).1 (by simpa [Finsupp.single_eq_of_ne c] using (coeffIff_2 cl).1 (he (j + 1)).1 Q) _
      (by rw [valuationSubringInProof_2]; omega)

theorem existsLieSubRange (cl : CardInjectiveSupportMonomialPrimes) (co : PlaceValuationIdentityCondition_4) (la : DerivationValuationIdentityCondition) (lo : DerivationPlaceCondition) {d : Derivation ℤ k k}
    {a : Derivation ℤ F F} {D : Finset (PlaceImpl k F)} {z : PlaceImpl k F → F} {N : ℕ} {e : PlaceImpl k F → ℕ → F}
    {q : Fin r → F} (ha : RedAlgebraMapMapAlgebraMapOnFunData d a) (hp : ValuationConditionCondition a D z N) (he : ∀ P ∈ D, addSubmonoidInProof X 1 P (z P) (e P))
    (hq : Submodule.span k (Set.range q) = X.R 1 0) : ∃ τ, ProdGtLieSubCondition X 1 a D z N e q τ := by
  have : ∀ i, ∃ m : Fin r → k, ∑ j, m j • q j = lieSub X 1 a (q i) -
      ∑ x ∈ D, ∑ j ∈ Finset.range N, prodGt X 1 (z x) x (valuationSubringInProof_2 j) (lieSub X 1 a (q i)) • e x j := fun i => by
    have matrixInProof_4 : ∀ P : PlaceImpl k F, P.oneLeFinrank (0 - 1 * X.K P) (q i) := fun P => by
      simpa using (coeffIff_2 cl).1 (hq.le (Submodule.subset_span ⟨i, rfl⟩)) P
    have off : ∀ (P : PlaceImpl k F) (c : PlaceImpl k F → ℕ → k), P.oneLeFinrank (0 - 1 * X.K P)
        (∑ x ∈ D.erase P, ∑ j ∈ Finset.range N, c x j • e x j) := fun P c =>
      P.sumMembership cl.addValuationWithTop _ _ _ fun x hx => P.sumMembership cl.addValuationWithTop _ _ _ fun j _ => algebraMapInProof_22 cl _ (by
        simpa [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hx).symm] using
          (coeffIff_2 cl).1 (he x (Finset.mem_of_mem_erase hx) j).1 P)
    refine (Submodule.mem_span_range_iff_exists_fun k).1 (hq.ge ((coeffIff_2 cl).2 fun P => ?_))
    by_cases c : P ∈ D
    · have z1Impl := (hp.1 P c).1
      have d0 := X.valueNeZero_19 cl.ratFunc cl.frameCondition cl.derivationCondition P z1Impl
      have tendstoGtAtTop : prodGt X 1 (z P) P (valuationSubringInProof_2 0) (lieSub X 1 a (q i)) = 0 := by
        obtain ⟨a1, -, -, -, ackBound_2, ackBound_3, -, -, valuationBoundContainsSpecialLe, -⟩ := co k F X P _ z1Impl
        have h1 := (((lo k F X d _ (valuationIdentity_68 (X := X) ha (-(a (z P) / X.D (z P))))).2 P _ z1Impl).2.1
          (Or.inl (by simp [d0])) _).1 ((valuationBoundContainsSpecialLe 1 0 _).1 (matrixInProof_4 P))
        rw [prodGt, ((la k F X).2.2.2 d a ha).2 1 _ _ d0]
        generalize q i / X.D (z P) ^ (1 : ℤ) = h at h1
        rw [show a h + ((1 : ℤ) : F) * (X.D (a (z P)) / X.D (z P)) * h =
          (a + valuationIdentity_11 X (-(a (z P) / X.D (z P)))) h + X.D (a (z P) * h) / X.D (z P) by simp; ring, a1, ackBound_3,
          (ackBound_2 _ _).1 h1 _ (by decide)]
        simp [valuationSubringInProof_2]
      rw [← Finset.add_sum_erase _ _ c, ← sub_sub]
      refine P.subEqAddNeg cl.unfoldVAdd cl.addValuationWithTop ((mulIffProdGt X co z1Impl 1 0 _).2 fun l hl => ?_) (off P _)
      obtain ⟨i', rfl⟩ : ∃ i', l = valuationSubringInProof_2 i' := ⟨(-l - 1).toNat, by rw [valuationSubringInProof_2]; omega⟩
      rw [← prodGtIdentity X co z1Impl, map_sub, map_sum, Finset.sum_congr rfl
        (g := fun j => if i' = j then prodGt X 1 (z P) P (valuationSubringInProof_2 j) (lieSub X 1 a (q i)) else 0) fun j _ => by
          rcases (he P c j).2 with ⟨-, rfl, -⟩ | h
          exacts [by simp [tendstoGtAtTop], by simp [prodGtIdentity, h]], Finset.sum_ite_eq, prodGtIdentity]
      split_ifs with h
      · exact sub_self _
      · rw [sub_zero]
        refine (mulIffProdGt X co z1Impl 1 (-N) _).1 (P.leTransInProof (by omega)
          ((((lo k F X d a ha).2 P _ z1Impl).1 N (hp.1 P c).2 _ _ (matrixInProof_4 P)).2 1)) _ ?_
        rw [Finset.mem_range] at h
        rw [valuationSubringInProof_2]
        omega
    · refine P.subEqAddNeg cl.unfoldVAdd cl.addValuationWithTop ?_ (Finset.erase_eq_of_notMem c ▸ off P _)
      simpa using (((lo k F X d a ha).2 P _ (P.evalIdentity_6 cl.ratFunc_3)).2.1 (hp.2 P c) _).2 1 (by simpa using matrixInProof_4 P)
  choose m hm using this
  exact ⟨_, Matrix.of m, fun i => eq_add_of_sub_eq (hm i).symm, rfl⟩

end

def PlaceValuationIdentityCondition_20 : Prop := AlgebraMapCondition fun k F _ _ _ _ X => ∀ f (D : Finset (PlaceImpl k F)) z N, D.Nonempty →
  ValuationConditionCondition (valuationIdentity_11 X f) D z N → ∃ σ : k, ∀ n ≥ (1 : ℤ), ∀ (r : ℕ) (q : Fin r → F) τ, LinearIndependentSubmoduleCondition k q (X.R n 0) →
    AddSubmonoidCondition_4 X n (valuationIdentity_11 X f) D z N q τ → τ = (ofSupportFiniteCoe n : k) * σ

def DerivationPlaceCondition_6 : Prop := AlgebraMapCondition fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) a (D D' : Finset (PlaceImpl k F)) z z'
  (N N' : ℕ), RedAlgebraMapMapAlgebraMapOnFunData d a → ValuationConditionCondition a D z N → D ⊆ D' → N < N' → (∀ P ∈ D, z' P = z P) → (∀ P ∈ D', P.valuationIdentity (z' P) = 1) →
    ValuationConditionCondition a D' z' N' ∧ ∀ n (e e' : PlaceImpl k F → ℕ → F) (r : ℕ) (q : Fin r → F) τ, (∀ P ∈ D, e' P = e P) →
      (∀ P ∈ D', addSubmonoidInProof X n P (z' P) (e' P)) → (∀ i, q i ∈ X.R n 0) → ProdGtLieSubCondition X n a D z N e q τ →
        ProdGtLieSubCondition X n a D' z' N' e' q τ

def DerivationPlaceCondition_5 : Prop := AlgebraMapCondition fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) (u : k) a a'
  (D D' : Finset (PlaceImpl k F)) z z' N N', RedAlgebraMapMapAlgebraMapOnFunData d a → RedAlgebraMapMapAlgebraMapOnFunData (u • d) a' → ValuationConditionCondition a D z N → ValuationConditionCondition a' D' z' N' →
    Disjoint D D' → D'.Nonempty → ∃ σ : k, ∀ n ≥ (1 : ℤ), ∀ (r : ℕ) (q : Fin r → F) τ τ', LinearIndependentSubmoduleCondition k q (X.R n 0) →
      AddSubmonoidCondition_4 X n a D z N q τ → AddSubmonoidCondition_4 X n a' D' z' N' q τ' → τ' = u * τ + (ofSupportFiniteCoe n : k) * σ

def DerivationPlaceCondition_7 : Prop := AlgebraMapCondition fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) a (D : Finset (PlaceImpl k F)) z N n
  (r : ℕ) (q : Fin r → F) (g : Matrix (Fin r) (Fin r) k) τ, RedAlgebraMapMapAlgebraMapOnFunData d a → (∀ P ∈ D, P.valuationIdentity (z P) = 1) →
    (∀ i, q i ∈ X.R n 0) → g.det ≠ 0 → AddSubmonoidCondition_4 X n a D z N q τ →
      AddSubmonoidCondition_4 X n a D z N (fun i => ∑ j, g i j • q j) (τ + d g.det / g.det)

open SmulDivAssocMk'ApplyTheory in
theorem isUnitDetMap : CardInjectiveSupportMonomialPrimes → PlaceValuationIdentityCondition_4 → MatrixPosDefCondition_7 → DerivationPlaceCondition_7 := by
  intro _ hC hJImpl k F _ _ _ _ X d a D z N n r q g τ hl hz hq hg hH
  obtain ⟨e, he, m, mulLeAdd, hτ⟩ := hH
  have hu : IsUnit g.det := isUnit_iff_ne_zero.mpr hg
  refine ⟨e, he, (g * m + g.map d) * g⁻¹, fun i => ?_, ?_⟩
  · beta_reduce at mulLeAdd ⊢
    have hc : ∀ x ∈ D, ∀ j : ℕ, prodGt X n (z x) x (valuationSubringInProof_2 j) (lieSub X n a (∑ l, g i l • q l)) =
        ∑ l, g i l * prodGt X n (z x) x (valuationSubringInProof_2 j) (lieSub X n a (q l)) := by
      intro x hx j
      obtain ⟨L, hL⟩ := prodGtIdentity_5 hC X x (hz x hx) n (valuationSubringInProof_2 j)
      have h0 : ∀ l, L (q l) = 0 := fun l => (hL _).symm.trans (prodGtEqZero_2 hC X x (hz x hx) n j (hq l))
      simp only [hL, lieSubIdentity X n hl, map_sum, map_add, map_smul, h0, smul_eq_mul, mul_zero, add_zero]
    have hp : ∑ x ∈ D, ∑ j ∈ Finset.range N, prodGt X n (z x) x (valuationSubringInProof_2 j) (lieSub X n a (∑ l, g i l • q l)) • e x j =
        ∑ l, g i l • ∑ x ∈ D, ∑ j ∈ Finset.range N, prodGt X n (z x) x (valuationSubringInProof_2 j) (lieSub X n a (q l)) • e x j := by
      rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun j _ => by rw [hc x hx j, Finset.sum_smul]]
      simp only [Finset.smul_sum, smul_smul]
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
    have hr : ∑ l, g i l • lieSub X n a (q l) = ∑ l, g i l • (∑ j, m l j • q j +
        ∑ x ∈ D, ∑ j ∈ Finset.range N, prodGt X n (z x) x (valuationSubringInProof_2 j) (lieSub X n a (q l)) • e x j) :=
      Finset.sum_congr rfl fun l _ => congrArg _ (mulLeAdd l)
    rw [hp, sumEqMulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one, lieSubIdentity X n hl]
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib, Matrix.map_apply]
    rw [← sumEqMulVec g m, hr]
    simp only [smul_add, Finset.sum_add_distrib]
    abel
  · rw [hτ, Matrix.add_mul, Matrix.trace_add, hJImpl k d r g hg, Matrix.mul_assoc, Matrix.trace_mul_comm,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
    ring

open HshiftHconstTheory in
theorem hliftFMembershipMap : CardInjectiveSupportMonomialPrimes → PlaceValuationIdentityCondition_4 → DerivationPlaceCondition → DerivationPlaceCondition_6 := by
  intro hL hC hO k F _ _ _ _ X d a D D' z z' N N' hlift fMembership hsub hN hz hz'
  have hnew : ∀ P ∈ D', P ∉ D → P.oneLeFinrank 0 (a (z' P)) := by
    intro P hP hdInProof
    have hp := P.evalIdentity_6 hL.ratFunc_3
    refine (((hO k F X d a hlift).2 P P.aevalIff_4 hp).2.1 (fMembership.2 P hdInProof) (z' P)).1 (Or.inr ?_)
    rw [hz' P hP]
    norm_num
  refine ⟨⟨fun P hP => ⟨hz' P hP, ?_⟩, fun P hP => fMembership.2 P fun h => hP (hsub h)⟩, ?_⟩
  · by_cases hdInProof : P ∈ D
    · rw [hz P hdInProof]
      exact P.leTransInProof (by omega) (fMembership.1 P hdInProof).2
    · exact P.leTransInProof (by omega) (hnew P hP hdInProof)
  intro n e e' r q τ he hpe hq hτ
  have hV : ∀ P ∈ D', ∀ f, P.oneLeFinrank (-(n * X.K P)) f → ∀ l < -((if P ∈ D then N else 0 : ℕ) : ℤ),
      prodGt X n (z' P) P l (lieSub X n a f) = 0 := by
    intro P hP f hf l hl
    obtain ⟨-, -, -, -, hgeImpl, -, -, -, hdivImpl, -⟩ := hC k F X P (z' P) (hz' P hP)
    obtain ⟨h1, h2, -, -⟩ := (hO k F X d a hlift).2 P (z' P) (hz' P hP)
    by_cases hdInProof : P ∈ D
    · simp only [hdInProof, ↓reduceIte] at hl
      exact prodGtEqZero X hgeImpl hdivImpl ((h1 N (by rw [hz P hdInProof]; exact (fMembership.1 P hdInProof).2) _ f hf).2 n) hl
    · simp only [hdInProof, ↓reduceIte, Nat.cast_zero] at hl
      exact prodGtEqZero X hgeImpl hdivImpl (M := 0) (by rw [sub_zero]; exact (h2 (hnew P hP hdInProof) f).2 n hf) hl
  have hW : ∀ P ∈ D', ∀ j : ℕ, (if P ∈ D then N else 0) ≤ j →
      prodGt X n (z' P) P (valuationSubringInProof_2 j) (lieSub X n a (e' P j)) - P.aevalEqZero_4 (z' P) 1 (a (z' P)) * ((valuationSubringInProof_2 j + n : ℤ) : k) = 0 := by
    intro P hP j hj
    obtain ⟨haddImpl, -, hshift, hconst, hgeImpl, -, -, -, hdivImpl, -⟩ := hC k F X P (z' P) (hz' P hP)
    have hDz := X.valueNeZero_19 hL.ratFunc hL.frameCondition hL.derivationCondition P (hz' P hP)
    rcases (hpe P hP j).2 with ⟨rfl, rfl, h0⟩ | h0
    · simp [h0, lieSub, valuationSubringInProof_2, ← prodGtIdentity X hC (hz' P hP)]
    have hreg := valuationSubringInProof_66 X (n := n) haddImpl hshift hconst hgeImpl hdivImpl hDz
      (e := fun l => if l = j then e' P j else z' P ^ valuationSubringInProof_2 l * X.D (z' P) ^ n) (fun i l => by
        by_cases c : l = j
        · simp [c, h0]
        · simp only [if_neg c, prodGtIdentity_3 hL hC X (hz' P hP), valuationSubringInProof_2, neg_inj, add_left_inj, Nat.cast_inj]) j
    simp only [if_true] at hreg
    have hsplit : e' P j = (e' P j - z' P ^ valuationSubringInProof_2 j * X.D (z' P) ^ n) + z' P ^ valuationSubringInProof_2 j * X.D (z' P) ^ n := by ring
    rw [hsplit, HshiftHconstTheory.lieSubIdentity_2, coeffLeOne X haddImpl, hV P hP _ hreg _ ?_,
      ((hO k F X d a hlift).2 P (z' P) (hz' P hP)).2.2.2 n (valuationSubringInProof_2 j) (valuationSubringInProof_2 j)]
    · simp
    · unfold valuationSubringInProof_2
      split_ifs at hj ⊢ <;> omega
  have hqr : ∀ (i : Fin r) (P : PlaceImpl k F), P.oneLeFinrank (-(n * X.K P)) (q i) := fun i P => by
    have h := (hL.placeCondition k F (n • X.K + 0) (q i)).1 (hq i) P
    simpa [Finsupp.smul_apply] using h
  have hrange : Finset.range N ⊆ Finset.range N' := fun j hj =>
    Finset.mem_range.2 ((Finset.mem_range.1 hj).trans_le hN.le)
  obtain ⟨m, hm1, hm2Impl⟩ := hτ
  unfold ProdGtLieSubCondition MatrixRangeCondition_2
  beta_reduce at hm1 hm2Impl ⊢
  refine ⟨m, fun i => (hm1 i).trans ?_, hm2Impl.trans ?_⟩
  · congr 1
    calc ∑ x ∈ D, ∑ j ∈ Finset.range N, prodGt X n (z x) x (valuationSubringInProof_2 j) (lieSub X n a (q i)) • e x j
        = ∑ x ∈ D, ∑ j ∈ Finset.range N, prodGt X n (z' x) x (valuationSubringInProof_2 j) (lieSub X n a (q i)) • e' x j :=
          Finset.sum_congr rfl fun x hx => by rw [hz x hx, he x hx]
      _ = ∑ x ∈ D, ∑ j ∈ Finset.range N', prodGt X n (z' x) x (valuationSubringInProof_2 j) (lieSub X n a (q i)) • e' x j :=
          Finset.sum_congr rfl fun x hx => Finset.sum_subset hrange  fun j _ hAddLeN => by
            rw [hV x (hsub hx) _ (hqr i x) _ (by simp only [hx, ↓reduceIte]; simp at hAddLeN; unfold valuationSubringInProof_2; omega),
              zero_smul]
      _ = _ := Finset.sum_subset hsub fun x hx hxD => Finset.sum_eq_zero fun j _ => by
            rw [hV x hx _ (hqr i x) _ (by simp only [hxD, ↓reduceIte, Nat.cast_zero]; unfold valuationSubringInProof_2; omega), zero_smul]
  · congr 1
    calc ∑ x ∈ D, ∑ j ∈ Finset.range N, (prodGt X n (z x) x (valuationSubringInProof_2 j) (lieSub X n a (e x j)) -
          x.aevalEqZero_4 (z x) 1 (a (z x)) * ((valuationSubringInProof_2 j + n : ℤ) : k))
        = ∑ x ∈ D, ∑ j ∈ Finset.range N, (prodGt X n (z' x) x (valuationSubringInProof_2 j) (lieSub X n a (e' x j)) -
          x.aevalEqZero_4 (z' x) 1 (a (z' x)) * ((valuationSubringInProof_2 j + n : ℤ) : k)) :=
          Finset.sum_congr rfl fun x hx => by rw [hz x hx, he x hx]
      _ = ∑ x ∈ D, ∑ j ∈ Finset.range N', (prodGt X n (z' x) x (valuationSubringInProof_2 j) (lieSub X n a (e' x j)) -
          x.aevalEqZero_4 (z' x) 1 (a (z' x)) * ((valuationSubringInProof_2 j + n : ℤ) : k)) :=
          Finset.sum_congr rfl fun x hx => Finset.sum_subset hrange  fun j _ hAddLeN =>
            hW x (hsub hx) j (by simp only [hx, ↓reduceIte]; simpa using hAddLeN)
      _ = _ := Finset.sum_subset hsub fun x hx hxD => Finset.sum_eq_zero fun j _ =>
            hW x hx j (by simp only [hxD, ↓reduceIte]; omega)

theorem haHpMap : CardInjectiveSupportMonomialPrimes → PlaceValuationIdentityCondition_4 → DerivationValuationIdentityCondition → DerivationPlaceCondition_6 → PlaceValuationIdentityCondition_20 → DerivationPlaceCondition_5 := by
  intro cl co la en comapIffValuation k F _ _ _ _ X d u a a' D D' z z' N N' ha ha' hp hp' hd hNeInProof
  have nm : ∀ P ∈ D', P ∉ D := fun P h => Finset.disjoint_right.1 hd h
  have hz : ∀ P ∈ D ∪ D', P.valuationIdentity (if P ∈ D then z P else z' P) = 1 := fun P hP => by
    split_ifs with h
    exacts [(hp.1 P h).1, (hp'.1 P (by simpa [h] using hP)).1]
  obtain ⟨p1, e1⟩ := en k F X d a D (D ∪ D') z _ N (N + N' + 1) ha hp Finset.subset_union_left (by omega)
    (fun P h => if_pos h) hz
  obtain ⟨p2, e2⟩ := en k F X _ a' D' (D ∪ D') z' _ N' (N + N' + 1) ha' hp' Finset.subset_union_right (by omega)
    (fun P h => if_neg (nm P h)) hz
  obtain ⟨f, hf⟩ : ∃ f, valuationIdentity_11 X f = a' + algebraMap k F (-u) • a := ⟨_, by
    rw [map_neg, neg_smul, ← sub_eq_add_neg, eq_sub_iff_add_eq']
    exact (((la k F X).2.2.2 _ _ (liftIdentity_8 ha u)).1 a' ha').symm⟩
  obtain ⟨σ, hσ⟩ := comapIffValuation k F X f _ _ _ (hNeInProof.mono Finset.subset_union_right) (hf ▸ p2.add cl (p1.smul cl _))
  refine ⟨σ, fun n hn r q τ τ' hq ⟨e, he, h⟩ ⟨e', heImpl, h'⟩ => ?_⟩
  have evalIdentity_4 : ∀ P ∈ D ∪ D', addSubmonoidInProof X n P (if P ∈ D then z P else z' P) (if P ∈ D then e P else e' P) := fun P hP => by
    split_ifs with c
    exacts [he P c, heImpl P (by simpa [c] using hP)]
  have idealSpan_2 : ∀ i, q i ∈ X.R n 0 := fun i => hq.2 ▸ Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨m, m1, prodEqMul⟩ := e1 n e _ r q τ (fun P h => if_pos h) evalIdentity_4 idealSpan_2 h
  obtain ⟨m', complexInProof_21, complexInProof_20⟩ := e2 n e' _ r q τ' (fun P h => if_neg (nm P h)) evalIdentity_4 idealSpan_2 h'
  have ap : ∀ g, valuationIdentity_11 X f g = a' g + (-u) • a g := fun g => by rw [hf, Algebra.smul_def]; rfl
  have li : ∀ g, lieSub X n (valuationIdentity_11 X f) g = lieSub X n a' g + (-u) • lieSub X n a g := fun g => by
    simp only [lieSub, ap, map_add, X.D.map_smul, smul_add, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    ring
  have lc : ∀ P ∈ D ∪ D', ∀ i g, prodGt X n (if P ∈ D then z P else z' P) P i (lieSub X n (valuationIdentity_11 X f) g) = _ :=
    fun P hP i g => by rw [li, ← prodGtIdentity X co (hz P hP), map_add, map_smul, prodGtIdentity, prodGtIdentity, smul_eq_mul]
  refine eq_add_of_sub_eq' (Eq.trans (by ring) (hσ n hn r q (τ' + -u * τ) hq ⟨_, evalIdentity_4, m' + (-u) • m, fun i => ?_, ?_⟩))
  · simp only []
    rw [Finset.sum_congr (s₁ := D ∪ D') rfl fun P hP => Finset.sum_congr rfl fun j _ => by rw [lc P hP], li]
    refine (congrArg₂ (fun x y => x + (-u) • y) (complexInProof_21 i) (m1 i)).trans ?_
    simp only [smul_add, Finset.smul_sum, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_smul, mul_smul,
      Finset.sum_add_distrib]
    abel
  · rw [prodEqMul, complexInProof_20, Matrix.trace_add, Matrix.trace_smul, mul_add, add_add_add_comm, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun P hP => ?_)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only []
    rw [lc P hP, ap, (co k F X P _ (hz P hP)).1, (co k F X P _ (hz P hP)).2.1]
    ring

theorem endCondition (fl : EndCondition_3) (fromBlocksIdentity : EndCondition_2) (cc : EtaleCoordinatesSourceCondition) (wi : WittVectorSubfieldCarrier) :
    CardInjectiveSupportMonomialPrimes → PlaceValuationIdentityCondition_4 → DerivationValuationIdentityCondition → EndCondition → PlaceValuationIdentityCondition_16 → PlaceValuationIdentityCondition_20 := by
  intro cl co la matrixInProof_91 cs k F _ _ _ hc X f D z N ⟨Q, hQ⟩ hp
  have := hc.charZeroInProof
  obtain ⟨z', hz', hD, hD'⟩ : ∃ z' : PlaceImpl k F → F, (∀ P : PlaceImpl k F, P.valuationIdentity (z' P) = 1) ∧ (∀ P ∈ D, z' P = z P) ∧
      ∀ P ∉ D, z' P = P.aevalIff_4 := by
    refine ⟨fun P => if P ∈ D then z P else P.aevalIff_4, fun P => ?_, fun P h => if_pos h, fun P h => if_neg h⟩
    by_cases h : P ∈ D
    · simpa [h] using (hp.1 P h).1
    · simpa [h] using P.evalIdentity_6 cl.ratFunc_3
  let α : F → PlaceImpl k F → ℤ → k := fun g P i => P.aevalEqZero_4 (z' P) i (g * X.D (z' P))
  refine ⟨(castGtDistinct (α 1) (α (X.x * f)) + castGtDistinct (α f) (α X.x)) / 12, fun n hn r q τ hq ⟨e, he, m, hm, hτ⟩ => ?_⟩
  obtain ⟨Y, hY, hG, ap, hT⟩ := cs k F X n z' hz'
  choose T hT subIsSymm using hT
  have sp : T f + T f = T 1 * T (X.x * f) - T (X.x * f) * T 1 + (T f * T X.x - T X.x * T f) :=
    LinearMap.ext fun g => by simpa [hT] using someInProof_4.split la X n f g
  have polynomialMvPolynomial : ∀ P i, i < (if P ∈ D.image id then 1 - (N : ℤ) else 0) → α f P i = 0 := fun P i hi => by
    refine ((co k F X P _ (hz' P)).2.2.2.2.1 _ _).1 ?_ i hi
    by_cases h : P ∈ D
    · simpa [h, hD P h] using (hp.1 P h).2
    · simpa [h, hD' P h] using hp.2 P h
  have ta : MatrixRangeCondition_2 (fun x i => Y.c (id x) i) (T f) n (fun x => α f (id x) 1) D N e q τ := by
    refine ⟨m, fun i => ?_, hτ.trans (congrArg _ (Finset.sum_congr rfl fun x hx => by simp [hY, hD x hx, hT, α]))⟩
    rw [hT]
    exact (hm i).trans (congrArg _ (Finset.sum_congr rfl fun x hx => by simp [hY, hD x hx]))
  have ap' : ∀ v : PlaceImpl k F × ℕ →₀ k, ∃ g, ∀ y : PlaceImpl k F × ℕ, y.1 ∉ D.image id → Y.mNePolynomial g y = v y := fun v =>
    (ap Q v).imp fun g hg y hy => hg y fun h => hy (by simp [h, hQ])
  have sq : ∀ g, g ∈ Submodule.span k (Set.range q) ↔ ∀ P, Y.G P 0 g := fun g => by simp [hq.2, coeffIff_2 cl, hG]
  rcases hn.eq_or_lt with rfl | hn'
  · have valuationLtOne_3 : ∀ P e, addSubmonoidInProof X 1 P (z' P) e → ∀ j, Y.mNePolynomial (e (j + 1)) = Finsupp.single (P, j + 1) 1 := fun P e he j =>
      Finsupp.ext fun y => by simp [EvenAevalIdentityValuationData.valuationSubringIdentity, hY, prodGtEqAdd X cl co hz' he, Finsupp.single_apply, Prod.ext_iff]
    have := mulEqAdd_26 fl fromBlocksIdentity cc wi ⟨fun _ _ _ _ h => h, hq.1, fun g hg => (sq g).2 fun P l hl => by
        rw [← show valuationSubringInProof_2 (-l - 1).toNat = l by rw [valuationSubringInProof_2]; omega]
        exact DFunLike.congr_fun hg (P, _),
      fun i P j => (sq _).1 (Submodule.subset_span ⟨i, rfl⟩) P _ (by rw [valuationSubringInProof_2]; omega),
      fun P j => (existsAddSubmonoid_3 X cl co (hz' P)).elim fun e he => ⟨_, valuationLtOne_3 P e he j⟩,
      fun x hx => valuationLtOne_3 x _ (hD x hx ▸ he x hx), ap'⟩ (subIsSymm f) (subIsSymm 1) (subIsSymm X.x) (subIsSymm (X.x * f)) sp polynomialMvPolynomial ta
    rw [show ofSupportFiniteCoe 1 = 1 from rfl, Int.cast_one]
    linear_combination this / 12
  have := matrixInProof_91 k F _ _ Y n ∅ ⊤ id D e r q _ _ _ _ _ _ _ _ N τ ⟨hn, fun _ _ _ _ h => h, by simp, by simp, by simp, hq.1,
    fun g => by simp [sq], fun x hx j => ⟨trivial, fun P _ i => ?_⟩, ap'⟩
    (subIsSymm f) (subIsSymm 1) (subIsSymm X.x) (subIsSymm (X.x * f)) sp (fun P i hi => polynomialMvPolynomial P i (by simpa using hi)) ta
  · simp only [Finset.sum_empty, mul_zero, add_zero] at this
    linear_combination this / 12
  · by_cases h : P = x
    · simp [h, hY, hD x hx, (he x hx j).2.resolve_left fun c => hn'.ne' c.1]
    · rw [if_neg fun c => h c.1]
      exact (hG P 0 _).2 (by simpa [Finsupp.single_eq_of_ne h] using (coeffIff_2 cl).1 (he x hx j).1 P) _
        (by rw [valuationSubringInProof_2]; omega)

end Arithmetic.FunctionFieldCurves.VariantsImpl
