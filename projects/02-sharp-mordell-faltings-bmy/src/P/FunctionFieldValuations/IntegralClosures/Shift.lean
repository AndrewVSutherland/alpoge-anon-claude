import P.FunctionFieldValuations.IntegralClosures.MvPolynomialEqZero

namespace Arithmetic.FunctionFieldValuations
namespace IUnionOrIUnionUnionDistribTheory
open AlgebraicFunctionFields.V IsLocalRing
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {U : ValuationSubring L} {f x y : L}

theorem genLeDetLog_2 {φ : L} (h : φ ∈ ({f, f⁻¹} : Set L)) (hU : φ ∈ U) : gen W.toSubring {φ} ≤ detLog W f U := fun x hx =>
  Subring.subset_closure ⟨φ, h, hU, 1, one_mem _, map_one _, by
    rw [one_mul]; exact isIntegral_algebraMap (x := (⟨x, hx⟩ : gen W.toSubring {φ}))⟩

theorem qMemIdealDep (h : f ∈ U) : f ∈ detLog W f U := genLeDetLog_2 (.inl rfl) h (genMembership rfl)

theorem detLogMembership_4 (h : f⁻¹ ∈ U) : f⁻¹ ∈ detLog W f U := genLeDetLog_2 (.inr rfl) h (genMembership rfl)

theorem algebraMapMembership (a : W) : algebraMap K L a ∈ detLog W f U := (U.mem_or_inv_mem f).elim
  (fun h => genLeDetLog_2 (.inl rfl) h (algebraMapMemGen a.2)) fun h => genLeDetLog_2 (.inr rfl) h (algebraMapMemGen a.2)

theorem algebraMapIdentity_586 (a : W) : isReducedCompleteOrthogonal W (x - algebraMap K L a) = isReducedCompleteOrthogonal W x := by
  ext V
  have m := (V.above a).2 a.2
  refine ⟨fun h => ⟨by simpa using add_mem h.1 m, fun b => ?_⟩, fun h => ⟨sub_mem h.1 m, fun b => ?_⟩⟩
  · simpa using h.2 (b - a)
  · simpa [sub_sub] using h.2 (a + b)

theorem valuationIff_108 : U.valuation x⁻¹ < 1 ↔ x = 0 ∨ x ∉ U := by
  rcases eq_or_ne x 0 with rfl | x0
  · simp
  · rw [← U.valuation_le_one_iff, map_inv₀, inv_lt_one₀ (zero_lt_iff.2 (by simpa using x0))]
    simp only [x0, false_or, not_le]

variable [IsAlgClosed K] [CharZero K] [submoduleInProof_4 K L] (h : ContractData_3) (hW : ∀ q : ℚ, (q : K) ∈ W)
include h hW

theorem cellLeExp (hf : Transcendental K f) (hU : HermiteCondition W U) (hx : ∀ U', HermiteCondition W U' → detLog W f U = detLog W f U' → x ∈ U') :
    x ∈ detLog W f U := by
  obtain ⟨_, _, -, hb, hQ⟩ := h.basic K L W hW
  by_cases m : MatrixAlgCondition K U f
  · rw [(h.contractInProof K L W hW f hf U hU).2.2.2.2.2.1 m]
    exact hx U hU rfl
  exact h.locality K L W hW f hf U hU m x (fun b _ e => (((hb b).2 x).2.1.1 (hx _ (hb b).1 e.symm)).1)
    fun Q e => (((hQ Q).2 x).2.1.1 (hx _ (hQ Q).1 e.symm)).1

theorem shift (hf : Transcendental K f) (hU : HermiteCondition W U) (a : W) (hx : x ∈ detLog W f U ∨ x⁻¹ ∈ detLog W f U) :
    x + algebraMap K L a ∈ detLog W f U ∨ (x + algebraMap K L a)⁻¹ ∈ detLog W f U := by
  obtain ⟨-, -, le, inv, -⟩ := h.contractInProof K L W hW f hf U hU
  by_cases m : x ∈ detLog W f U
  · exact .inl (add_mem m (algebraMapMembership a))
  have m' := hx.resolve_left m
  have x0 : x ≠ 0 := fun e => m (e ▸ zero_mem _)
  have l : U.valuation x⁻¹ < 1 := ((U.valuation_le_one_iff _).2 (le m')).lt_of_ne fun e => m (inv_inv x ▸ inv _ m' e)
  have := inv _ (add_mem (one_mem _) (mul_mem m' (algebraMapMembership a))) (U.valuation.map_one_add_of_lt (by
    rw [map_mul]; exact mul_lt_one_of_lt_of_le l ((U.valuation_le_one_iff _).2 ((hU _).2 a.2))))
  refine .inr ?_
  convert mul_mem m' this using 1
  rw [← mul_inv, mul_add, mul_one, mul_inv_cancel_left₀ x0]

theorem addInclusion_6 (a : ∀ U, HermiteCondition W U → x ∈ U ∨ y ∈ U) : isReducedCompleteOrthogonal W x ⊆ isReducedCompleteOrthogonal W (x + y) := fun V m => by
  obtain ⟨_, _, hV, hb, -⟩ := h.basic K L W hW
  obtain ⟨_, -, mv, -⟩ := hV V
  have t := (mv x).1 m
  obtain ⟨P, hP⟩ := existsHeightOneSpectrumAsIdeal (t := (V.polynomialIdentity x)⁻¹) (fun e => t (IsAlgebraic.inv_iff.1 e)) 0
  have x0 : V.polynomialIdentity x ≠ 0 := fun e => t (e ▸ isAlgebraic_zero)
  rw [map_zero, sub_zero, map_inv₀, inv_lt_one₀ (zero_lt_iff.2 (by simpa using x0))] at hP
  obtain ⟨hy, le⟩ := ((hb ⟨V, P⟩).2 y).2.1.1 ((a _ (hb ⟨V, P⟩).1).resolve_left fun e =>
    hP.not_ge (((hb ⟨V, P⟩).2 x).2.1.1 e).2)
  have e : P.1 (V.polynomialIdentity x + V.polynomialIdentity y) = P.1 (V.polynomialIdentity x) := P.1.map_add_eq_of_lt_left (le.trans_lt hP)
  refine (mv _).2 ?_
  rw [V.polynomialIdentityIdentity_2 m.1 hy]
  exact transcendentalInProof_5 P (fun z => by rw [← e, z, map_zero] at hP; exact not_lt_zero hP) (e ▸ hP.ne')

theorem addEqUnion (a : ∀ U, HermiteCondition W U → x ∈ U ∨ y ∈ U) : isReducedCompleteOrthogonal W (x + y) = isReducedCompleteOrthogonal W x ∪ isReducedCompleteOrthogonal W y := by
  refine Set.Subset.antisymm (fun V m => ?_) (Set.union_subset (addInclusion_6 h hW a)
    (add_comm x y ▸ addInclusion_6 h hW fun U hU => (a U hU).symm))
  obtain ⟨_, _, hV, -⟩ := h.basic K L W hW
  obtain ⟨_, -, mv, -⟩ := hV V
  have : x ∈ V.V ∧ y ∈ V.V := (a _ V.above).elim (fun e => ⟨e, by simpa using sub_mem m.1 e⟩)
    fun e => ⟨by simpa using sub_mem m.1 e, e⟩
  have t := (mv _).1 m
  rw [V.polynomialIdentityIdentity_2 this.1 this.2] at t
  by_contra n
  exact t ((not_not.1 fun e => n (.inl ((mv _).2 e))).add (not_not.1 fun e => n (.inr ((mv _).2 e))))

theorem signIdentity (hf : Transcendental K f) (e : x + y = f) (a : ∀ U, HermiteCondition W U → x ∈ U ∨ y ∈ U) (hU : HermiteCondition W U)
    (hx : x ∈ U) (hy : y ∉ U) {U' : ValuationSubring L} (hU' : HermiteCondition W U') (c : detLog W f U = detLog W f U') : y ∉ U' := by
  have pairIdentity : f ≠ 0 := fun z => hf (z ▸ isAlgebraic_zero)
  have existsNumberFieldFinrank : f ∉ U := fun m => hy (by simpa [← e] using sub_mem m hx)
  have i : f⁻¹ ∈ detLog W f U := detLogMembership_4 ((U.mem_or_inv_mem f).resolve_left existsNumberFieldFinrank)
  have dom := (h.contractInProof K L W hW f hf U hU).2.2.2.2.2.2.2.1
  have l : U.valuation f⁻¹ < 1 := valuationIff_108.2 (.inr existsNumberFieldFinrank)
  have q : x * f⁻¹ = 1 - y * f⁻¹ := by rw [eq_sub_iff_add_eq, ← add_mul, e, mul_inv_cancel₀ pairIdentity]
  have m : x * f⁻¹ ∈ detLog W f U := cellLeExp h hW hf hU fun U' hU' c => by
    have := ((dom U' hU').1 c _ i).1
    exact (a U' hU').elim (mul_mem · this) fun m => q ▸ sub_mem (one_mem _) (mul_mem m this)
  have l' := ((dom U' hU').1 c _ m).2 (by
    rw [map_mul, mul_comm]; exact mul_lt_one_of_lt_of_le l ((U.valuation_le_one_iff _).2 hx))
  intro m'
  rw [q, U'.valuation.map_one_sub_of_lt (by
    rw [map_mul, mul_comm]
    exact mul_lt_one_of_lt_of_le (((dom U' hU').1 c _ i).2 l) ((U'.valuation_le_one_iff _).2 m'))] at l'
  exact l'.false

theorem addMembership_15 (hf : Transcendental K f) (e : x + y = f) (a : ∀ U, HermiteCondition W U → x ∈ U ∨ y ∈ U) (hU : HermiteCondition W U) :
    x ∈ detLog W f U ∨ x⁻¹ ∈ detLog W f U := by
  by_cases hx : x ∈ U
  · refine .inl (cellLeExp h hW hf hU fun U' hU' c => ?_)
    by_cases hy : y ∈ U
    · have : f ∈ U' := (h.contractInProof K L W hW f hf U' hU').2.2.1 (c ▸ qMemIdealDep (e ▸ add_mem hx hy))
      exact (a U' hU').elim id fun m => by simpa [← e] using sub_mem this m
    · exact (a U' hU').resolve_right (signIdentity h hW hf e a hU hx hy hU' c)
  · exact .inr (cellLeExp h hW hf hU fun U' hU' c => (U'.mem_or_inv_mem x).resolve_left (signIdentity h hW hf
      ((add_comm _ _).trans e) (fun U hU => (a U hU).symm) hU ((a U hU).resolve_left hx) hx hU' c))

theorem starIdentity (hx : Transcendental K x) (hy : Transcendental K y) : ∃ f, Transcendental K f ∧
    isReducedCompleteOrthogonal W f = isReducedCompleteOrthogonal W x ∪ isReducedCompleteOrthogonal W y ∧ ∀ U, HermiteCondition W U → (x ∈ detLog W f U ∨ x⁻¹ ∈ detLog W f U) ∧
      (y ∈ detLog W f U ∨ y⁻¹ ∈ detLog W f U) := by
  obtain ⟨_, _, hV, -⟩ := h.basic K L W hW
  obtain ⟨c, hc⟩ := equivLeCard (W := W) (σ := Fin 2) (mvPolynomialEqZero (K := K) x y)
  have a : ∀ U, HermiteCondition W U → (x - algebraMap K L (c 0))⁻¹ ∈ U ∨ (y - algebraMap K L (c 1))⁻¹ ∈ U := fun U hU => by
    have := hc U hU
    rw [Fin.exists_fin_two] at this
    refine this.imp ?_ ?_ <;>
      exact fun l => (U.valuation_le_one_iff _).1 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ l)
  have s : ∀ z, Transcendental K z → ∀ b : W, isReducedCompleteOrthogonal W (z - algebraMap K L b)⁻¹ = isReducedCompleteOrthogonal W z := fun z hz b =>
    (h.closure K L W hW _ fun e => hz (by simpa using e.add (isAlgebraic_algebraMap (b : K)))).2.2.1.trans
      (algebraMapIdentity_586 b)
  have e := addEqUnion h hW a
  rw [s x hx, s y hy] at e
  obtain ⟨V, m⟩ := (h.closure K L W hW x hx).2.1
  have t := ((hV V).2.2.2 _ (e.ge (.inl m))).1
  refine ⟨_, t, e, fun U hU => ⟨?_, ?_⟩⟩
  · simpa using shift h hW t hU (c 0) (x := x - algebraMap K L (c 0))
      (by simpa using (addMembership_15 h hW t rfl a hU).symm)
  · simpa using shift h hW t hU (c 1) (x := y - algebraMap K L (c 1))
      (by simpa using (addMembership_15 h hW t (add_comm _ _) (fun U hU => (a U hU).symm) hU).symm)

end IUnionOrIUnionUnionDistribTheory
open IUnionOrIUnionUnionDistribTheory

theorem consInductionMemSingleton (h : ContractData_3) : SubTranscendentalCondition := by
  intro K L _ _ _ _ _ _ W hW s ne
  induction ne using Finset.Nonempty.cons_induction with
  | singleton x =>
    refine fun t => ⟨x, t x (by simp), by simp, fun U hU y hy => ?_⟩
    rw [Finset.mem_singleton.1 hy]
    exact (U.mem_or_inv_mem x).imp qMemIdealDep detLogMembership_4
  | cons x s n ne ih =>
    intro t
    obtain ⟨y, hy, e, m⟩ := ih fun z hz => t z (Finset.mem_cons_of_mem hz)
    obtain ⟨f, hf, e', m'⟩ := starIdentity h hW (t x (Finset.mem_cons_self _ _)) hy
    refine ⟨f, hf, by rw [e', e]; simp [Set.iUnion_or, Set.iUnion_union_distrib], fun U hU z hz => ?_⟩
    rcases Finset.mem_cons.1 hz with rfl | hz
    · exact (m' U hU).1
    · have := ((h.contractInProof K L W hW f hf U hU).2.2.2.2.2.2.2.2 y hy (m' U hU).2).1
      exact (m U hU z hz).imp (this ·) (this ·)

end Arithmetic.FunctionFieldValuations
