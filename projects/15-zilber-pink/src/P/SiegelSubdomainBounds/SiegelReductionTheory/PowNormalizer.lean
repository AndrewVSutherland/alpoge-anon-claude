import P.MixedShimuraVarieties.LieAlgebraLifts.MemSupportIffCoeffSum
import P.SiegelThetaBounds.ThetaNullValues.Shift
import P.SiegelSubdomainBounds.SiegelReductionTheory.CardFactorial
import P.SiegelSubdomainBounds.SiegelReductionTheory.CardFactorial2
import P.SiegelSubdomainBounds.SiegelReductionTheory.HcCardFactorial2
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.PolynomialBounds
open Matrix Complex SiegelModularVarieties Filter Topology Kronecker
open SiegelOptimalBounds (E ContainsSpecialLinearImpl Le)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def valuationSubringInProof (j R : ℕ) (f : ℕ → ℕ) : Prop := ∃ e : ℕ, Le j R e ∧ ∀ N, f N ≤ (N + 2) ^ e
section
variable {i j R : ℕ} {f h : ℕ → ℕ}
theorem valuationSubringInProof.mono (x : valuationSubringInProof i R f) (y : i ≤ j := by decide) : valuationSubringInProof j R f := x.imp fun _ x => ⟨x.1.mono y, x.2⟩
theorem valuationSubringInProof.const (R c : ℕ) (x : Le 2 R c := by first | exact SiegelOptimalBounds.Le.subInProof_2 (by assumption) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)) :
    valuationSubringInProof 2 R fun _ => c := ⟨c, x, fun N => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) c)⟩
theorem valuationSubringInProof.idImpl (R : ℕ) : valuationSubringInProof 0 R fun N => N := ⟨1, Le.ackBound, fun N => by simp⟩
theorem valuationSubringInProof.mul : valuationSubringInProof i R f → valuationSubringInProof j R h → valuationSubringInProof (max i j + 1) R fun N => f N * h N := fun ⟨a, x, ha⟩ ⟨b, y, hb⟩ =>
  ⟨a + b, (x.mono (le_max_left _ _)).add (y.mono (le_max_right _ _)),
    fun N => pow_add (N + 2) a b ▸ Nat.mul_le_mul (ha N) (hb N)⟩
theorem valuationSubringInProof.add : valuationSubringInProof i R f → valuationSubringInProof j R h → valuationSubringInProof (max i j + 1 + 1) R fun N => f N + h N := fun ⟨a, x, ha⟩ ⟨b, y, hb⟩ =>
  ⟨a + b + 1, ((x.mono (le_max_left _ _)).add (y.mono (le_max_right _ _))).add Le.ackBound, fun N => by
    have h1 := (ha N).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
    have h2 := (hb N).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
    rw [pow_succ]
    nlinarith [Nat.zero_le ((N + 2) ^ (a + b) * N)]⟩
theorem valuationSubringInProof.pow' {k : ℕ} : valuationSubringInProof i R f → Le j R k → valuationSubringInProof (max i j + 1) R fun N => f N ^ k := fun ⟨a, x, ha⟩ y =>
  ⟨a * k, (x.mono (le_max_left _ _)).mul (y.mono (le_max_right _ _)),
    fun N => pow_mul (N + 2) a k ▸ Nat.pow_le_pow_left (ha N) k⟩
theorem valuationSubringInProof.pow (k : ℕ) (x : valuationSubringInProof i R f) (y : k ≤ 65536 := by decide) : valuationSubringInProof (max i 0 + 1) R fun N => f N ^ k :=
  x.pow' (Le.mvPolynomialOfNat y)
theorem valuationSubringInProof.comp : valuationSubringInProof i R f → valuationSubringInProof j R h → valuationSubringInProof (max (max j 2 + 1 + 1) i + 1) R fun N => f (h N) := fun ⟨_, x, ha⟩ hh =>
  ((hh.add (valuationSubringInProof.const R 2)).pow' x).imp fun _ hb => ⟨hb.1, fun N => (ha _).trans (hb.2 N)⟩
theorem valuationSubringInProof.val {N : ℕ} (x : valuationSubringInProof i R f) (y : Le i R N) : Le (i + 1 + 2) R (f N) :=
  let ⟨_, a, b⟩ := x; ((y.add Le.ackBound).pow (a.mono (Nat.le_succ i))).lamInProof_2 (b N)
end
theorem valuationSubringConst (R : ℕ) (κ : Type) [Fintype κ] (h : Fintype.card κ ≤ R := by assumption) : valuationSubringInProof 6 R (valuationLePow κ) :=
  ((valuationSubringInProof.const R _ (Le.primrecGtFactorial (j := 0) (Le.subInProof_2 h))).mul
    (((valuationSubringInProof.idImpl R).add (valuationSubringInProof.const R 1)).pow' (Le.subInProof_2 (j := 0) h))).mono
theorem valuationSubringCardFactorial (R : ℕ) (κ : Type) [Fintype κ] (h : Fintype.card κ ≤ R := by assumption) : valuationSubringInProof 7 R (cardFactorial κ) :=
  ((valuationSubringConst R κ).comp ((valuationSubringInProof.const R (Fintype.card κ)).mul ((valuationSubringInProof.idImpl R).mul (valuationSubringInProof.idImpl R)))).mono
def subalgebraInProof_5 (g r R : ℕ) : Prop := Fintype.card (idealMvPowerSeries_2 g) ≤ R ∧ Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) ≤ R ∧ Fintype.card (idealMvPowerSeries_2 g × Fin r) ≤ R ∧
  Fintype.card (Fin r × Fin r) ≤ R ∧ Fintype.card (idealMvPowerSeries_2 (g + r)) ≤ R ∧ Fintype.card (idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r)) ≤ R
theorem subalgebraInProof_51 {R₀ R : ℕ} (hB : ContainsSpecialLinearImpl R₀) (hg : g ≤ R₀) (hr : r ≤ R₀) (h : E 1 R₀ ≤ R) : subalgebraInProof_5 g r R := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine le_trans (SiegelOptimalBounds.integralBoundEqMin hB ?_) h <;>
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] <;>
    repeat' first | exact Le.subInProof_2 hg | exact Le.subInProof_2 hr | apply Le.mul | apply Le.add

theorem submoduleMatrix_202 {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] :
    SubmoduleSpanCondition (⊤ : Submodule ℚ (Matrix m n ℚ)) 1 := fun A _ => by
  rw [matrix_eq_sum_single A]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  rw [show single i j (A i j) = A i j • single i j (1 : ℚ) by simp]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨trivial, singleInProof_9 i j⟩)
theorem submoduleInProof_616 (m1 : SubringSubalgebraCondition) {p q s} (hp : p = ⊥ ∨ p = ⊤) (hq : SubmoduleSpanCondition q 1) (hs : SubmoduleSpanCondition s 1) :
    SubmoduleSpanCondition (submoduleInProof_105 (g := g) (r := r) m1 p q s) (1 + Fintype.card (idealMvPowerSeries_2 g) * (1 * 1)) := by
  rintro _ ⟨⟨c, a, v, S⟩, ⟨h1, h2, h3, -⟩, rfl⟩
  have ib : ∀ a v S, IBImpl 1 a → IBImpl 1 v → IBImpl 1 S → IBImpl (1 + Fintype.card (idealMvPowerSeries_2 g) * (1 * 1)) (subringSubalgebra_2 ℚ m1 ((0 : ℚ), a, v, S) : matrixSymplecticGroup (g + r) ℚ) :=
    fun a v S x y z => by have := cardInProof_88 (k := 0) zero_le_one x y z; rwa [Nat.cast_zero] at this
  rw [show (c, a, v, S) = c • (1, 0, 0, 0) + (0, a, 0, 0) + (0, 0, v, 0) + (0, 0, 0, S) by simp, map_add, map_add, map_add,
    map_smul]
  let Z : Set (matrixSymplecticGroup (g + r) ℚ) := {A ∈ submoduleInProof_105 m1 p q s | IBImpl (1 + Fintype.card (idealMvPowerSeries_2 g) * (1 * 1)) A}
  refine add_mem (add_mem (add_mem ?_
    (push (s := Z) hq (subringSubalgebra_2 ℚ m1 ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inl ℚ _ _) (fun B b m => ⟨⟨(0, _, 0, 0),
      ⟨zero_mem _, m, zero_mem _, trivial⟩, rfl⟩, ib _ 0 0 ⟨B, b, rfl⟩ matrixInProof_295 matrixInProof_295⟩) a h2))
    (push (s := Z) hs (subringSubalgebra_2 ℚ m1 ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inl ℚ _ _) (fun B b m => ⟨⟨(0, 0, _, 0),
      ⟨zero_mem _, zero_mem _, m, trivial⟩, rfl⟩, ib 0 _ 0 matrixInProof_295 ⟨B, b, rfl⟩ matrixInProof_295⟩) v h3))
    (push (s := Z) submoduleMatrix_202 (subringSubalgebra_2 ℚ m1 ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _) (fun B b _ =>
      ⟨⟨(0, 0, 0, _), ⟨zero_mem _, zero_mem _, zero_mem _, trivial⟩, rfl⟩, ib 0 0 _ matrixInProof_295 matrixInProof_295 ⟨B, b, rfl⟩⟩) S trivial)
  rcases hp with rfl | rfl
  · rw [show c = 0 from h1, zero_smul]; exact zero_mem _
  · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, ⟨trivial, zero_mem _, zero_mem _, trivial⟩, rfl⟩, ?_⟩)
    have := cardInProof_88 (g := g) (r := r) (k := 1) le_rfl matrixInProof_295 matrixInProof_295 matrixInProof_295
    rwa [Nat.cast_one] at this
theorem lowIdentity_19 (c : ℚ) (a v S) (j : Fin r) : analyticAtIdentity c a v S *ᵥ low ℚ g j = (-c) • low ℚ g j := by
  ext i
  obtain ⟨x | x | x, rfl⟩ := (e3Impl g r).surjective i <;>
    simp [show low ℚ g j = Pi.single (e3Impl g r (.inr (.inl j))) 1 from rfl, analyticAtIdentity, detEqFromCols, one_apply, Pi.single_apply]
  split_ifs <;> simp
theorem existsValuationSubringSubmodule (m1 : SubringSubalgebraCondition) (R : ℕ) (hd : subalgebraInProof_5 g r R) {p q s} (hp : p = ⊥ ∨ p = ⊤) (hq : SubmoduleSpanCondition q 1) (hs : SubmoduleSpanCondition s 1) :
    ∃ f, valuationSubringInProof 14 R f ∧ ∀ U N, MvPolynomialTotalDegreeCondition_2 U N → SubmoduleSpanCondition (U ⊓ submoduleInProof_105 (g := g) (r := r) m1 p q s) (f N) := by
  obtain ⟨d1, -, -, -, -, valueEqZero_18⟩ := hd
  exact ⟨_, ((valuationSubringCardFactorial R _ valueEqZero_18).comp ((valuationSubringInProof.idImpl R).add ((valuationSubringCardFactorial R _ valueEqZero_18).comp ((valuationSubringInProof.const R 1).add
    ((valuationSubringInProof.const R (Fintype.card (idealMvPowerSeries_2 g))).mul (valuationSubringInProof.const R (1 * 1))))))).mono,
    fun _ _ hU => cardFactorial_7 (hU.degreeOfLeN (cardFactorial_8 (submoduleInProof_616 m1 hp hq hs)))⟩
theorem existsValuationSubring_2 (m1 : SubringSubalgebraCondition) (R : ℕ) (hd : subalgebraInProof_5 g r R) {𝔭 : Submodule ℚ (matrixSymplecticGroup (g + r) ℚ)} (h : ∀ A, A ∈ 𝔭 ↔ LowLieCondition A) :
    ∃ f, valuationSubringInProof 17 R f ∧ ∀ U N, MvPolynomialTotalDegreeCondition_2 U N → SubmoduleSpanCondition (U ⊓ 𝔭) (f N) := by
  obtain ⟨f, pf, hf⟩ := existsValuationSubringSubmodule m1 R hd (.inr rfl) submoduleMatrix_202 submoduleMatrix_202
  have valuationIdentity_8 := hd.2.2.2.2.1
  let Φ : matrixSymplecticGroup (g + r) ℚ →ₗ[ℚ] matrixSymplecticGroup (g + r) ℚ := LinearMap.mulRight ℚ (J (Fin (g + r)) ℚ) ∘ₗ
    (transposeLinearEquiv _ _ ℚ ℚ).toLinearMap + LinearMap.mulLeft ℚ (J (Fin (g + r)) ℚ)
  have e : MvPolynomialTotalDegreeCondition_2 (LinearMap.ker Φ) (Fintype.card (idealMvPowerSeries_2 (g + r)) * (1 * 1) + Fintype.card (idealMvPowerSeries_2 (g + r)) * (1 * 1)) :=
    ⟨Set.range fun p : idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r) => entryLinearMap ℚ ℚ p.1 p.2 ∘ₗ Φ, by
      rintro _ ⟨p, rfl⟩
      exact iffMatrixMono.2 fun a b => iffMatrixMono.1 (((singleInProof_9 a b).algebraicIndependentEqZero.mul matrixOneApply).add (matrixOneApply.mul (singleInProof_9 a b))) p.1 p.2,
    fun x => ⟨by rintro hx _ ⟨p, rfl⟩; exact congrFun (congrFun hx p.1) p.2,
      fun hx => Matrix.ext fun a b => hx _ ⟨(a, b), rfl⟩⟩⟩
  have n := (valuationSubringInProof.const R (Fintype.card (idealMvPowerSeries_2 (g + r)))).mul (valuationSubringInProof.const R (1 * 1))
  refine ⟨_, (pf.comp ((valuationSubringInProof.idImpl R).add (n.add n))).mono, fun U N hU => ?_⟩
  have : 𝔭 = LinearMap.ker Φ ⊓ submoduleInProof_105 m1 ⊤ ⊤ ⊤ := Submodule.ext fun A => (h A).trans ⟨fun x => ⟨x.1, by
      obtain ⟨c, a, v, S, -, -, e⟩ := (aevalIff_7 m1).1 x
      exact (submoduleIff_31 m1).2 ⟨c, trivial, a, trivial, v, trivial, S, e.symm⟩⟩, fun x => ⟨x.1, by
      obtain ⟨c, -, a, -, v, -, S, rfl⟩ := (submoduleIff_31 m1).1 x.2
      exact ⟨-c, lowIdentity_19 c a v S⟩⟩⟩
  rw [this, ← inf_assoc]
  exact hf _ _ (hU.degreeOfLeN e)

theorem existsValuationSubringLieSubalgebra (n : Type) [Fintype n] [DecidableEq n] (R : ℕ) (d1 : Fintype.card n ≤ R)
    (d2 : Fintype.card (n × n) ≤ R) : ∃ f, valuationSubringInProof 9 R f ∧ ∀ (𝔪 : LieSubalgebra ℚ (Matrix n n ℚ)) N,
    SubmoduleSpanCondition 𝔪.toSubmodule N → MvPolynomialTotalDegreeCondition_2 𝔪.normalizer.toSubmodule (f N) := by
  refine ⟨_, valuationSubringInProof.mono ((valuationSubringInProof.const R (Fintype.card (n × n))).mul ((valuationSubringCardFactorial R (n × n)).mul
    (((valuationSubringInProof.const R (Fintype.card n)).mul ((valuationSubringInProof.const R 1).mul (valuationSubringInProof.idImpl R))).add
      ((valuationSubringInProof.const R (Fintype.card n)).mul ((valuationSubringInProof.idImpl R).mul (valuationSubringInProof.const R 1)))))), fun 𝔪 N h => ?_⟩
  obtain ⟨Λ, h1, h2⟩ := cardFactorial_8 h
  refine ⟨{l' | ∃ l ∈ Λ, ∃ y ∈ 𝔪, IBImpl N y ∧ l' = l ∘ₗ (LinearMap.mulRight ℚ y - LinearMap.mulLeft ℚ y)}, ?_, fun x => ?_⟩
  · rintro _ ⟨l, hl, y, -, hy, rfl⟩
    exact iffMatrixMono.2 fun i j => (h1 l hl).val (((singleInProof_9 i j).mul hy).intermediateFieldGt (hy.mul (singleInProof_9 i j)))
  · refine (𝔪.mem_normalizer_iff x).trans ⟨?_, fun hx y hy => ?_⟩
    · rintro hx _ ⟨l, hl, y, hy, -, rfl⟩
      exact (h2 _).1 (hx y hy) l hl
    · exact Submodule.span_le (p := 𝔪.toSubmodule.comap (LinearMap.mulLeft ℚ x - LinearMap.mulRight ℚ x)) |>.2
        (fun z hz => (h2 _).2 fun l hl => hx _ ⟨l, hl, z, hz.1, hz.2, rfl⟩) (h hy)
theorem existsValuationSubringMatrix (s1 : matrixInProof_59) (s3Impl : NumberFieldIndepConditionCondition) (m n : Type) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {c : ℝ}
    (hc : 0 < c) (R₀ R : ℕ) (hB : ContainsSpecialLinearImpl R₀) (d0 : Fintype.card (m × n) ≤ R₀) (d1 : (c ^ 2)⁻¹ ≤ R₀) (hR : SiegelOptimalBounds.E 5 R₀ ≤ R) :
    ∃ f, valuationSubringInProof 11 R f ∧ ∀ (Q : Matrix m m ℝ) χ (Q' : Matrix n n ℝ) χ' (E : Matrix m m ℤ) (E' : Matrix n n ℤ)
      (U : Submodule ℚ (Matrix m n ℚ)) (𝒢 : Set (Matrix m n ℤ)) (X : ℕ), submoduleInProof_3 c Q χ → submoduleInProof_3 c Q' χ' →
      (∀ x ∈ 𝒢, aevalIdentity_14 ℚ x ∈ U) → U ≤ Submodule.span ℚ (aevalIdentity_14 ℚ '' 𝒢) → (∀ x ∈ 𝒢, ∀ y ∈ 𝒢, |((E * x * E')ᵀ * y).trace| ≤ X) →
      (∀ x ∈ U, ∃ z ∈ submoduleMatrix_6 ℝ U, Q * matrixInProof_4 x * Q' = aevalIdentity_14 ℝ E * z * aevalIdentity_14 ℝ E') → SubmoduleSpanCondition U (f X) := by
  obtain ⟨C, d2, hC⟩ := hcCardFactorial (m × n) (c ^ 2) (by positivity) R₀ hB d0 d1
  have d3 : ⌈C⌉₊ ≤ R := (Nat.ceil_le.2 d2).trans hR
  have mulLePow : Fintype.card (m × n) ≤ R := (SiegelOptimalBounds.cardLeMinpoly 5 d0).trans hR
  obtain ⟨c', -, hc'⟩ := s1 (m × n) (c ^ 2) (by positivity)
  refine ⟨_, valuationSubringInProof.mono ((valuationSubringInProof.const R ⌈C⌉₊).mul ((((valuationSubringConst R (m × n)).pow 2).mul (valuationSubringInProof.const R (Fintype.card (m × n)))).add (valuationSubringInProof.const R 1))),
    fun Q χ Q' χ' E E' U 𝒢 X w w' g1 g2 continuousLinearMapInProof subgroupInProof_2 => ?_⟩
  have hw := ((s3Impl m n c Q χ hc w).2 Q' χ' w').1
  have hp := (hc' _ _ hw).1
  have hu := hp.det_pos.ne'.isUnit
  obtain ⟨H, D, h1, h2, h3, h4, h5, -, h7⟩ := proj (fun x : 𝒢 => matrixInProof_208 ℤ x.1) _ (E ⊗ₖ E'ᵀ) X hp (fun x => by
      obtain ⟨z, hz, e⟩ := subgroupInProof_2 _ (g1 x.1 x.2)
      refine ⟨matrixInProof_208 ℝ z, submoduleMatrixSubmodule_2 ℝ g2 ((Submodule.span ℝ _).comap (matrixInProof_208 ℝ).toLinearMap) ?_ hz, ?_⟩
      · rintro _ ⟨y, hy, rfl⟩
        rw [aevalIdentityIdentity_33]
        exact Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩
      · rw [matrixInProof_4, aevalIdentityIdentity_33] at e
        rw [← w'.1.eq, show matrixInProof_33 (E ⊗ₖ E'ᵀ) = aevalIdentity_14 ℝ E ⊗ₖ (aevalIdentity_14 ℝ E')ᵀ from Matrix.ext fun _ _ => Int.cast_mul _ _,
          matrixIdentity_548, ← e]
        exact matrixIdentity_548 Q Q' (aevalIdentity_14 ℝ x.1))
    fun x y => by rw [matrixIdentity_548, traceIdentity_9]; exact continuousLinearMapInProof _ x.2 _ y.2
  have h8Impl := hC _ _ ((valuationLePow (m × n) X ^ 2 * Fintype.card (m × n) + 1 : ℕ) : ℝ) {H} hw (by positivity) (by
      rintro _ rfl
      rw [h5, trace_mul_comm, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hu, matrixInProof_33, ← aevalIdentityIdentity_30]
      refine (AddMonoidHom.map_trace (Int.castAddHom ℝ) _).symm.trans_le ?_
      have := mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2)
        (Nat.cast_nonneg (α := ℤ) (Fintype.card (m × n)))
      rw [Int.coe_castAddHom]
      beta_reduce
      exact_mod_cast (h7.trans this).trans (le_add_of_nonneg_right zero_le_one)) H rfl (by
      rw [Matrix.mul_assoc, h5, nonsing_inv_mul_cancel_left _ _ hu]
      exact Submodule.subset_span ⟨H, rfl, rfl⟩)
  refine g2.trans (Submodule.span_le.2 ?_)
  rintro _ ⟨x, hx, rfl⟩
  have h9Impl : (D : ℚ) • aevalIdentity_14 ℚ x = ∑ k, (x k.1 k.2 : ℚ) • aevalIdentity_14 ℚ ((matrixInProof_208 ℤ).symm (Hᵀ k)) := by
    ext i j
    have : ∑ k, H (i, j) k * x k.1 k.2 = D * x i j := congrFun (h3 ⟨x, hx⟩) (i, j)
    rw [Matrix.sum_apply]
    show (D : ℚ) * (x i j : ℤ) = ∑ k, (x k.1 k.2 : ℚ) * (H (i, j) k : ℤ)
    simp only [mul_comm (H _ _)] at this
    exact_mod_cast this.symm
  rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℚ).2 h1), h9Impl]
  refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨aevalIdentityMemU (fun y : 𝒢 => g1 y.1 y.2) (h4 k), _, fun i j => ?_, rfl⟩)
  have := (h8Impl (i, j) k).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (Nat.cast_nonneg _))
  show |H (i, j) k| ≤ _
  exact_mod_cast this
theorem normalizerMembership_2 (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (addBound_3 : LieSubmoduleCondition) (s1 : matrixInProof_59) (s3Impl : NumberFieldIndepConditionCondition) (m1 : SubringSubalgebraCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (lieInProof_5 : IsSymmSubDepCondition)
    (g r : ℕ) {c : ℝ} (hc : 0 < c)
    (R₀ : ℕ) (hB : ContainsSpecialLinearImpl R₀) (hg : g ≤ R₀) (hr₀ : r ≤ R₀) (hc' : c⁻¹ ≤ R₀) (R : ℕ) (hR : E 9 R₀ ≤ R) : ∃ f, valuationSubringInProof 29 R f ∧ ∀ (𝔨 𝔪 : Lie (g + r)) T (γ : submoduleAddSubmonoid g) b s N, s.IsSymm →
      numberFieldHeight (mulMembership (derivationInProof γ.1) b s) 𝔨 𝔪 → SubmoduleSpanCondition 𝔪.toSubmodule N → SubSubmoduleCondition 𝔨 T → MatrixIsSymmHermiteHermiteData c (rankLeMinpoly T) → submatrixIdentity_2 g r ∈ 𝔨.normalizer →
      SubmoduleSpanCondition (valuationBound_7 𝔨).toSubmodule (f N) ∧ SubmoduleSpanCondition (valuationEqOne_3 𝔨) (f N) ∧ SubmoduleSpanCondition (subInProof_7 𝔨) (f N) := by
  have hd : subalgebraInProof_5 g r R := subalgebraInProof_51 hB hg hr₀ ((SiegelOptimalBounds.monotoneNatOfLeSuccXBoundLe (by decide) _).trans hR)
  obtain ⟨d1, d2, d3, mulLePow, valuationIdentity_8, valueEqZero_18⟩ := id hd
  obtain ⟨u1, primrecGtUnpair, wittVector, -⟩ : subalgebraInProof_5 g r (E 2 R₀) := subalgebraInProof_51 hB hg hr₀ (SiegelOptimalBounds.monotoneNatOfLeSuccXBoundLe (by decide) _)
  obtain ⟨c1, u4, hc1, h4⟩ := cardFactorial_3 g c hc R₀ hB hg hc'
  obtain ⟨c2, hNLeT_2, hc2Impl, h1⟩ := cardFactorial_6 (idealMvPowerSeries_2 g) c1 hc1 _ (hB.E 2) u1 u4
  rw [SiegelOptimalBounds.addIdentity_3] at hNLeT_2
  have hc3 : 0 < min (min c1 c2) 1 := by positivity
  have hSupportEqSumLeCardNsmul : (min (min c1 c2) 1)⁻¹ ≤ E 3 R₀ := by
    rcases min_choice (min c1 c2) 1 with e | e <;> rw [e]
    · rcases min_choice c1 c2 with e | e <;> rw [e]
      exacts [SiegelOptimalBounds.castLeRBound u4, hNLeT_2]
    · rw [_root_.inv_one]; exact_mod_cast le_trans (by decide) (hB.E 3)
  have hAddEqProd : (min (min c1 c2) 1 ^ 2)⁻¹ ≤ E 4 R₀ := by
    rw [← inv_pow]; exact SiegelOptimalBounds.xLeAdd hB (SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow (SiegelOptimalBounds.AbsOfNonnegLeRflCondition.subInProof_2 (by positivity) hSupportEqSumLeCardNsmul) Le.ackBound)
  have hIsUnitEqFrame : E 5 (E 4 R₀) ≤ R := (SiegelOptimalBounds.addIdentity_3 5 4 R₀).trans_le hR
  obtain ⟨tendstoGtAtTop, polynomialIff, hr0⟩ := existsValuationSubringMatrix s1 s3Impl (idealMvPowerSeries_2 g) (idealMvPowerSeries_2 g) hc3 _ R (hB.E 4) (SiegelOptimalBounds.up primrecGtUnpair) hAddEqProd hIsUnitEqFrame
  obtain ⟨r1, inlEqA, hr1⟩ := existsValuationSubringMatrix s1 s3Impl (idealMvPowerSeries_2 g) (Fin r) hc3 _ R (hB.E 4) (SiegelOptimalBounds.up wittVector) hAddEqProd hIsUnitEqFrame
  obtain ⟨pairIdentity, tLeFinrank, rEqZero⟩ := existsValuationSubringSubmodule m1 R hd (.inl rfl) submoduleMatrix_202 submoduleMatrix_202
  obtain ⟨f1, pf1Impl, hf1⟩ := existsValuationSubringSubmodule m1 R hd (q := ⊥) (.inl rfl) bot_le submoduleMatrix_202
  obtain ⟨f2, pf2, hf2⟩ := existsValuationSubringSubmodule m1 R hd (q := ⊥) (s := ⊥) (.inl rfl) bot_le bot_le
  have mvPolynomialInProof := tLeFinrank.comp (valuationSubringCardFactorial R (idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r)))
  have k1Impl := pf1Impl.comp (valuationSubringCardFactorial R (idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r)))
  have n0 := valuationSubringInProof.const R (Fintype.card (idealMvPowerSeries_2 g))
  refine ⟨_, valuationSubringInProof.mono (((polynomialIff.comp ((valuationSubringInProof.const R (Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g))).mul
      ((n0.mul ((n0.mul ((valuationSubringInProof.const R 1).mul mvPolynomialInProof)).mul (valuationSubringInProof.const R 1))).mul mvPolynomialInProof))).add
    (inlEqA.comp ((valuationSubringInProof.const R (Fintype.card (idealMvPowerSeries_2 g × Fin r))).mul ((n0.mul ((valuationSubringInProof.const R 1).mul k1Impl)).mul k1Impl)))).add
    (pf2.comp (valuationSubringCardFactorial R (idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r))))), fun 𝔨 𝔪 T γ b s N hs cjImpl hm hN hr hw => ?_⟩
  have hγ := ((l2Impl g).2.1 γ).1
  have hu := SymplecticGroup.symplectic_det hγ
  have hp := hN.2.1
  obtain ⟨-, a2, a3, -⟩ := lieInProof_5 g r T hN.1
  obtain ⟨t1, -, -, univPiFinset⟩ := a3 𝔨 hp hw
  obtain ⟨n1, n2Impl, -⟩ := (a2 _ _ _ t1).2.1 (univPiFinset hN).1
  have finsuppStrictBound := (h4 _ hr).1
  have w1Impl := (s3Impl _ Unit c1 _ _ hc1 finsuppStrictBound).1 _ hc3 ((min_le_left _ _).trans (min_le_left _ _))
  have w2Impl := (s3Impl _ Unit c2 _ _ hc2Impl (h1 _ _ finsuppStrictBound).2).1 _ hc3 ((min_le_left _ _).trans (min_le_right _ _))
  have submoduleExpSym := (s3Impl (Fin r) Unit 1 1 (fun _ => 1) one_pos ⟨isSymm_one, fun _ => one_pos, fun i j => by
    rw [one_apply]; split_ifs <;> simp, fun m => by simp [dotProduct, sq]⟩).1 _ hc3 (min_le_right _ _)
  have e := cardFactorial_8 hm
  have i1Impl : γ.1 * γ⁻¹.1 = 1 := by rw [← Submonoid.coe_mul, mul_inv_cancel]; rfl
  have j1Impl := SymplecticGroup.mem_iff'.1 γ.2
  have j2Impl := SymplecticGroup.mem_iff.1 γ⁻¹.2
  have hz : aevalIdentity_14 ℚ γ⁻¹.1 = (derivationInProof γ.1)⁻¹ := (mulEqOne_9 γ).symm
  refine ⟨wordInProof (hr0 _ _ _ _ (J _ ℤ) (J _ ℤ) _ {z | aevalIdentity_14 ℚ z ∈ valuationBound_7 𝔨 ∧ ∀ i j, |(γ.1 * z * γ⁻¹.1) i j| ≤ pairIdentity (cardFactorial (idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r)) N)} _
      w1Impl w2Impl (fun _ h => h.1) (fun x hx => ?_) (fun x hx y hy => ?_) fun x hx => ?_)
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)),
    wordInProof (hr1 _ _ _ _ (J _ ℤ) 1 _ {z | aevalIdentity_14 ℚ z ∈ valuationEqOne_3 𝔨 ∧ ∀ i j, |(γ.1 * z) i j| ≤ f1 (cardFactorial (idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r)) N)} _
      w1Impl submoduleExpSym (fun _ h => h.1) (fun x hx => ?_) (fun x hx y hy => ?_) fun x hx => ?_)
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)), wordInProof (fun x hx => ?_) (Nat.le_add_left _ _)⟩
  · have h2 := (cjImpl _).1 ((valuationBoundIff_2 m1 hp).1 hx)
    rw [mulMembershipEqAdd prodEqMul hγ b hs 0 (t1.1 x hx)] at h2
    refine Set.mem_of_eq_of_mem ?_ (push (rEqZero _ _ e) (mulRightLinearMap _ ℚ (derivationInProof γ.1) ∘ₗ
      mulLeftLinearMap _ ℚ (derivationInProof γ.1)⁻¹ ∘ₗ depInProof_5 ℚ) (fun B hB hB' => ?_) _
      ⟨h2, (submoduleIff_31 m1).2 ⟨0, rfl, _, trivial, _, trivial, _, rfl⟩⟩)
    · show x = (derivationInProof γ.1)⁻¹ * depInProof_5 ℚ _ * derivationInProof γ.1
      rw [depEqA, Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ hu, nonsing_inv_mul_cancel_left _ _ hu]
    · obtain ⟨_, rfl, a, -, v, -, S, e1⟩ := (submoduleIff_31 m1).1 hB'.2
      obtain ⟨v', S', b1Impl, -⟩ := pNeNatDegree_2 m1 prodEqMul hγ b hs hp cjImpl (e1.symm ▸ hB'.1 :)
      have e2 : aevalIdentity_14 ℚ (γ⁻¹.1 * depInProof_5 ℤ B * γ.1) = (derivationInProof γ.1)⁻¹ * depInProof_5 ℚ (aevalIdentity_14 ℚ B) * derivationInProof γ.1 := by
        rw [aevalIdentityIdentity_30, aevalIdentityIdentity_30, hz]; rfl
      refine ⟨_, ⟨?_, fun i j => ?_⟩, e2⟩
      · rw [e2, ← e1, depEqA]
        exact (valuationBoundIff_2 m1 hp).2 (submoduleIdentity m1 hp hw b1Impl).1
      · rw [Matrix.mul_assoc, Matrix.mul_assoc _ γ.1, i1Impl, Matrix.mul_one, ← Matrix.mul_assoc, i1Impl, Matrix.one_mul]
        exact hB _ _
  · have e1 : J (Fin g) ℤ * x * J (Fin g) ℤ =
        γ.1ᵀ * (J (Fin g) ℤ * (γ.1 * x * γ⁻¹.1) * J (Fin g) ℤ) * γ⁻¹.1ᵀ := by
      conv_lhs => rw [← congrArg₂ (fun A B => A * x * B) j1Impl j2Impl]
      simp only [Matrix.mul_assoc]
    rw [e1, transpose_mul, transpose_mul γ.1ᵀ, transpose_transpose, transpose_transpose, Matrix.mul_assoc,
      trace_mul_comm, Matrix.mul_assoc _ γ.1, Matrix.mul_assoc _ (γ.1 * y)]
    exact traceLeCard_4 (mulLeCard_9 (mulLeCard_9 oneApplyAevalIdentityLe hx.2) oneApplyAevalIdentityLe) hy.2
  · refine ⟨_, (addBound_3 g _ _ n1).1 _ (matrixMemSubmoduleMatrix hx), ?_⟩
    have e1 : (matrixInProof_17 (rankLeMinpoly T))⁻¹ = -(ofRealIdentity (rankLeMinpoly T) * J (Fin g) ℝ) := Matrix.inv_eq_right_inv (by
      rw [matrixInProof_17, neg_mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc (ofRealIdentity _), ((l1 g).1 _ hr.1).1, neg_one_mul, mul_neg,
        J_squared, neg_neg])
    rw [e1, matrixInProof_17, aevalIdentityIdentity_22]
    simp only [neg_mul, mul_neg, neg_neg, Matrix.mul_assoc]
  · have h2 := (cjImpl _).1 ((iffSubmoduleSpanLe_2 m1).1 hx)
    rw [mulMembershipEqAdd_2 prodEqMul hγ b hs] at h2
    refine Set.mem_of_eq_of_mem ?_ (push (hf1 _ _ e) (mulLeftLinearMap _ ℚ (derivationInProof γ.1)⁻¹ ∘ₗ submoduleZMod_9 ℚ) (fun B hB hB' => ?_) _
      ⟨h2, (submoduleIff_31 m1).2 ⟨0, rfl, 0, rfl, _, trivial, _, rfl⟩⟩)
    · rw [LinearMap.comp_apply, submoduleZModEqV, zero_smul, add_zero]
      exact (nonsing_inv_mul_cancel_left _ _ hu).symm
    · obtain ⟨_, rfl, _, rfl, v, -, S, e1⟩ := (submoduleIff_31 m1).1 hB'.2
      obtain ⟨v', S', b1Impl, -, b2Impl⟩ := pNeNatDegree_2 m1 prodEqMul hγ b hs hp cjImpl (e1.symm ▸ hB'.1 :)
      have e2 : aevalIdentity_14 ℚ (γ⁻¹.1 * submoduleZMod_9 ℤ B) = (derivationInProof γ.1)⁻¹ * submoduleZMod_9 ℚ (aevalIdentity_14 ℚ B) := by rw [aevalIdentityIdentity_30, hz]; rfl
      refine ⟨_, ⟨?_, fun i j => ?_⟩, e2⟩
      · rw [e2, ← e1, submoduleZModEqV, ← (b2Impl rfl rfl).1]
        exact (submoduleIdentity m1 hp hw b1Impl).2.1
      · rw [← Matrix.mul_assoc, i1Impl, Matrix.one_mul]
        exact hB _ _
  · have e1 : J (Fin g) ℤ * x = γ.1ᵀ * (J (Fin g) ℤ * (γ.1 * x)) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, j1Impl]
    rw [Matrix.mul_one, e1, transpose_mul γ.1ᵀ, transpose_transpose, Matrix.mul_assoc]
    exact traceLeCard_4 (mulLeCard_9 oneApplyAevalIdentityLe hx.2) hy.2
  · refine ⟨_, Submodule.neg_mem _ (n2Impl x hx).1, ?_⟩
    rw [matrixInProof_17, aevalIdentityIdentity_22, aevalIdentity_14, Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc (J _ _)]
  · have h2 := (cjImpl _).1 ((iffSubmoduleSpanLe m1).1 hx)
    rw [mulMembershipEqAdd_2 prodEqMul hγ b hs] at h2
    simp only [Matrix.mul_zero, zero_smul, add_zero, valueEqZero_73, mul_zero] at h2
    refine Set.mem_of_eq_of_mem (sIdentity_32 0 0 0 x).symm (push (hf2 _ _ e) (placeValuationIdentity ℚ) (fun B hB hB' => ?_) _
      ⟨h2, (submoduleIff_31 m1).2 ⟨0, rfl, 0, rfl, 0, rfl, _, rfl⟩⟩)
    obtain ⟨_, rfl, _, rfl, _, rfl, S, e1⟩ := (submoduleIff_31 m1).1 hB'.2
    obtain ⟨v', S', b1Impl, -, b2Impl⟩ := pNeNatDegree_2 m1 prodEqMul hγ b hs hp cjImpl (e1.symm ▸ hB'.1 :)
    refine ⟨?_, placeValuationIdentity ℤ B, fun i j => hB _ _, rfl⟩
    rw [← e1, sIdentity_32, ← (b2Impl rfl rfl).2 rfl]
    exact (submoduleIdentity m1 hp hw b1Impl).2.2
theorem subringNeNatAbs (m1 : SubringSubalgebraCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (modelInProof : DetMatrixCondition) (sizeInProof : LieIntegralBoundCondition) (modelInProof_3 : SubDerivationCondition) (lieInProof_5 : IsSymmSubDepCondition) (g r : ℕ)
    (R : ℕ) (hd : subalgebraInProof_5 g r R) : ∃ f, valuationSubringInProof 19 R f ∧
    ∀ (𝔥 𝔪 : Lie (g + r)) T (γ : submoduleAddSubmonoid (g + r)) N, baseVarInProof γ → numberFieldHeight (derivationInProof γ.1) 𝔥 𝔪 → SubmoduleSpanCondition 𝔪.toSubmodule N → IntegralIdentityLogCondition 𝔥 T →
      ∃ (z : ℤ) (v : subringInProof_9 g r ℤ) (S : subalgebraInProof_3 r ℤ), z ≠ 0 ∧ z.natAbs ≤ f N ∧ analyticAtIdentity (z : ℚ) 0 (aevalIdentity_14 ℚ v) (aevalIdentity_14 ℚ S) ∈ 𝔥 := by
  obtain ⟨d1, d2, d3, mulLePow, valuationIdentity_8, valueEqZero_18⟩ := id hd
  obtain ⟨f, pf, hf⟩ := existsValuationSubringSubmodule m1 R hd (q := ⊥) (.inr rfl) bot_le submoduleMatrix_202
  refine ⟨_, valuationSubringInProof.mono ((pf.comp (valuationSubringCardFactorial R (idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r)))).add (valuationSubringInProof.const R 1)), fun 𝔥 𝔪 T γ N hγ cjImpl hm hA => ?_⟩
  rcases Nat.eq_zero_or_pos r with hr | hr
  · refine ⟨1, 0, 0, one_ne_zero, Nat.le_add_left _ _, ?_⟩
    rw [(bIdentity_2 _ 0 _ 0 (aevalIdentity_14 ℚ 0) 0 (aevalIdentity_14 ℚ 0) 0 m1).2 ⟨.inl hr, rfl, (matrixInProof_323 ℚ).map_zero, (matrixInProof_323 ℚ).map_zero⟩, subringEqZero m1]
    exact 𝔥.zero_mem
  obtain ⟨γ₀, b, s, h0, hs, e⟩ := derivationEqMulMembership prodEqMul hγ
  obtain ⟨⟨v₀, s₀, h1, h2⟩, -⟩ := lieInProof_5 g r T hA.1
  have q1Impl := mulMembership_2 prodEqMul (one_mem _) v₀ h1
  obtain ⟨𝔨, c1⟩ := existsExistsDerivationIsUnitNonsing (isUnitDet_6 q1Impl) 𝔥
  obtain ⟨v, S, h3, -⟩ := pNeNatDegree_2 m1 prodEqMul (one_mem _) v₀ h1 hA.2.1 c1 (((sizeInProof g r).2.2 _ ((modelInProof g r T hA.1).2.2.2 _ q1Impl).1).2.1 𝔨
    ((((modelInProof_3 g r _ q1Impl).2.2.2 _ _ c1).2.2 T hA.1).2.1 hA).2.2 h2)
  rw [Matrix.mul_zero, Matrix.zero_mul, cjImpl, e, mulMembershipEqAdd_2 prodEqMul h0 b hs] at h3
  by_contra hn
  have h4 := push (hf _ _ (cardFactorial_8 hm)) (entryLinearMap ℚ ℚ (e3Impl g r (.inr (.inr ⟨0, hr⟩))) (e3Impl g r (.inr (.inr ⟨0, hr⟩))))
    (s := {0}) (fun B hB hB' => by
      obtain ⟨t, -, _, rfl, v', -, S', e1⟩ := (submoduleIff_31 m1).1 hB'.2
      obtain ⟨v, S, b1Impl, b2Impl, -⟩ := pNeNatDegree_2 m1 prodEqMul h0 b hs hA.2.1 (e ▸ cjImpl) (e1.symm ▸ hB'.1 :)
      rw [Matrix.mul_zero, Matrix.zero_mul] at b1Impl b2Impl
      rw [← e, e1, mulEqOne_9, derivationInProof, derivationInProof, ← aevalIdentityIdentity_30, ← aevalIdentityIdentity_30] at b2Impl
      have t1 := (inrEqC t 0 v' S' ⟨0, hr⟩).symm.trans (congrFun (congrFun e1 _) _)
      by_contra h5
      refine hn ⟨_, submoduleZMod_9 ℤ (γ⁻¹.1 * B * γ.1), placeValuationIdentity ℤ (γ⁻¹.1 * B * γ.1), fun h => h5 (Int.cast_eq_zero.2 h),
        Nat.le_succ_of_le (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (hB _ _))), ?_⟩
      rw [t1, (submoduleZModEqV t 0 v S).symm.trans (congrArg (submoduleZMod_9 ℚ) b2Impl), (sIdentity_32 t 0 v S).symm.trans (congrArg (placeValuationIdentity ℚ) b2Impl)] at b1Impl
      exact b1Impl) _ ⟨h3, (submoduleIff_31 m1).2 ⟨_, trivial, 0, rfl, _, trivial, _, rfl⟩⟩
  rw [Submodule.span_zero_singleton] at h4
  exact one_ne_zero ((inrEqC _ _ _ _ _).symm.trans h4)
def LieSubringCondition_3 (g r : ℕ) (c : ℝ) (e : ℕ) : Prop := ∀ (𝔩 : Lie (g + r)) T N, MorGtSubmoduleCondition c T → SubSubmoduleCondition 𝔩 T → TotalDegreeCondition 𝔩 N →
  ∃ (q : ℕ) (v₀ : subringInProof_9 g r ℤ) (s₀ : subalgebraInProof_3 r ℤ) (lieInProof_138 : Lie (g + r)), 0 < q ∧ q ≤ (N + 2) ^ e ∧ s₀.IsSymm ∧
    (∀ i j, |v₀ i j| ≤ (N + 2) ^ e) ∧ (∀ i j, |s₀ i j| ≤ (N + 2) ^ e) ∧
    numberFieldHeight (mulMembership 1 ((q : ℚ)⁻¹ • v₀.map Int.cast) ((q : ℚ)⁻¹ • s₀.map Int.cast)) lieInProof_138 𝔩 ∧ submatrixIdentity_2 g r ∈ lieInProof_138.normalizer ∧
    (IntegralIdentityLogCondition 𝔩 T → submatrixIdentity_2 g r ∈ lieInProof_138) ∧ SubmoduleSpanCondition (valuationBound_7 lieInProof_138).toSubmodule ((N + 2) ^ e) ∧ SubmoduleSpanCondition (valuationEqOne_3 lieInProof_138) ((N + 2) ^ e) ∧
    SubmoduleSpanCondition (subInProof_7 lieInProof_138) ((N + 2) ^ e)
theorem existsSubalgebraValuationIdentity (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (addBound_3 : LieSubmoduleCondition) (s1 : matrixInProof_59) (s3Impl : NumberFieldIndepConditionCondition) (m1 : SubringSubalgebraCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition)
    (modelInProof : DetMatrixCondition) (sizeInProof : LieIntegralBoundCondition) (modelInProof_3 : SubDerivationCondition) (lieInProof_5 : IsSymmSubDepCondition) (g r : ℕ) {c : ℝ} (hc : 0 < c)
    (R₀ : ℕ) (hB : ContainsSpecialLinearImpl R₀) (hg : g ≤ R₀) (hr₀ : r ≤ R₀) (hc' : c⁻¹ ≤ R₀) (R : ℕ) (hR : E 9 R₀ ≤ R) :
    ∃ e, Le 55 R e ∧ LieSubringCondition_3 g r c e := by
  have hd : subalgebraInProof_5 g r R := subalgebraInProof_51 hB hg hr₀ ((SiegelOptimalBounds.monotoneNatOfLeSuccXBoundLe (by decide) _).trans hR)
  obtain ⟨d1, d2, d3, mulLePow, valuationIdentity_8, valueEqZero_18⟩ := id hd
  obtain ⟨fpImpl, pp, hp⟩ := normalizerMembership_2 l1 l2Impl addBound_3 s1 s3Impl m1 prodEqMul lieInProof_5 g r hc R₀ hB hg hr₀ hc' R hR
  obtain ⟨f1, pf1Impl, hf1⟩ := subringNeNatAbs m1 prodEqMul modelInProof sizeInProof modelInProof_3 lieInProof_5 g r R hd
  obtain ⟨𝔭, hp1, hp2⟩ := (sizeInProof g r).2.1
  obtain ⟨fn, existsIsUnitFactorial_2, hn⟩ := existsValuationSubringLieSubalgebra (idealMvPowerSeries_2 (g + r)) R valuationIdentity_8 valueEqZero_18
  obtain ⟨singleMembership, pi, hi⟩ := existsValuationSubring_2 m1 R hd (𝔭 := 𝔭.toSubmodule) hp1
  have P0 := (valuationSubringInProof.idImpl R).add (pi.comp existsIsUnitFactorial_2)
  have colIdentityMemValuationSubring := (valuationSubringInProof.const R (Fintype.card (idealMvPowerSeries_2 g × Fin r))).mul ((valuationSubringCardFactorial R (idealMvPowerSeries_2 g × Fin r)).comp (pp.comp P0))
  have BinaryPolynomialImpl := (valuationSubringInProof.const R (Fintype.card (Fin r × Fin r))).mul ((valuationSubringCardFactorial R (Fin r × Fin r)).comp (pp.comp P0))
  have n0 := valuationSubringInProof.const R (Fintype.card (idealMvPowerSeries_2 g))
  obtain ⟨e, heImpl, he⟩ := (((valuationSubringInProof.const R 2).mul ((pf1Impl.comp P0).pow 2)).mul ((((valuationSubringInProof.const R 1).add colIdentityMemValuationSubring).add BinaryPolynomialImpl).add
    (n0.mul (n0.mul (((valuationSubringInProof.const R 1).add colIdentityMemValuationSubring).mul colIdentityMemValuationSubring))))).add pp
  refine ⟨e, heImpl.mono (by decide), fun 𝔩 T N hT hN hS => ?_⟩
  replace he := he N
  beta_reduce at he
  obtain ⟨γ, 𝔪, hγ, cjImpl, hm⟩ := existsBaseVarDerivation l2Impl hS
  have hQDistinct := ((prodEqMul g r).2.2.1 γ hγ).1
  obtain ⟨γ₀, b₀, s₀, h0, hs₀, eγ⟩ := derivationEqMulMembership prodEqMul hγ
  have par : ∀ (𝔨 𝔥 𝔫 : Lie (g + r)) b s M, s.IsSymm → numberFieldHeight (mulMembership 1 b s) 𝔨 𝔥 → numberFieldHeight (derivationInProof γ.1) 𝔥 𝔫 → SubmoduleSpanCondition 𝔫.toSubmodule M →
      SubSubmoduleCondition 𝔥 T → submatrixIdentity_2 g r ∈ 𝔨.normalizer → _ := fun 𝔨 𝔥 𝔫 b s M hs c1 c2 h1 h2 h3 =>
    hp 𝔨 𝔫 _ γ₀ _ _ M ((hs₀.add hs).add ((isSymmInProof_2 b₀ (derivationInProof γ₀.1 * b) m1).smul (2 : ℚ)⁻¹)) (by
      have := aInProof_3 c1 c2
      rwa [eγ, (((prodEqMul g r).1 ℚ).2.2 _ h0 b₀ s₀).2.1, Matrix.mul_one] at this) h1 ((mulMembership_29 prodEqMul modelInProof_3 hs c1 hT.1).1 h2)
      ((injectivePolynomial l2Impl m1 maxLeMaxRightMap hT.1 (-b) hs.neg).1.symm ▸ hT.2.1) h3
  obtain ⟨𝔥, 𝔫, c2, g1, g2, continuousLinearMapInProof, subgroupInProof_2⟩ : ∃ 𝔥 𝔫, numberFieldHeight (derivationInProof γ.1) 𝔥 𝔫 ∧ SubmoduleSpanCondition 𝔫.toSubmodule (N + singleMembership (fn N)) ∧ IntegralIdentityLogCondition 𝔥 T ∧
      𝔥 ≤ 𝔩.normalizer ∧ (IntegralIdentityLogCondition 𝔩 T → 𝔥 ≤ 𝔩) := by
    by_cases hA : IntegralIdentityLogCondition 𝔩 T
    · exact ⟨𝔩, 𝔪, cjImpl, wordInProof hm (Nat.le_add_right _ _), hA, 𝔩.le_normalizer, fun _ => le_rfl⟩
    obtain ⟨a1, a2, -, a4Impl, -⟩ := (sizeInProof g r).2.2 T hT.1
    refine ⟨𝔩.normalizer ⊓ 𝔭, 𝔪.normalizer ⊓ 𝔭, fun A => and_congr (normalizerInProof_2 (isUnitDet_6 hQDistinct) cjImpl A) ?_,
      wordInProof (hi _ _ (hn 𝔪 N hm)) (Nat.le_add_left _ _), ⟨hT.1, fun A h => (hp1 A).1 h.2, Submodule.span_mono
        (Set.image_mono (le_inf ((a4Impl 𝔩 hN.2.1).1 hN) (a2 _ (hp2 T hT.1).1.2.2) :)) a1.2.2⟩, inf_le_left,
      fun h => absurd h hA⟩
    obtain ⟨𝔨, c3Impl⟩ := existsExistsDerivationIsUnitNonsing (isUnitDet_6 hQDistinct) 𝔭
    obtain ⟨lieComap, ofNatCond⟩ := existsDerivation (isUnitDet_6 hQDistinct) 𝔭
    exact ⟨fun h => (hp1 _).2 (((((modelInProof_3 g r _ hQDistinct).2.2.2 _ _ c3Impl).2.2 T hT.1).2.1 (hp2 T hT.1).1).2.1 _ ((c3Impl A).1 h)),
      fun h => (hp1 _).2 (((((modelInProof_3 g r _ (modelInProof_3 g r _ hQDistinct).1).2.2.2 _ _ (derivationInProof_5 (isUnitDet_6 hQDistinct) ofNatCond)).2.2 T hT.1).2.1
        (hp2 T hT.1).1).2.1 _ ((ofNatCond A).2 h))⟩
  obtain ⟨z, v, S, z0, z1Impl, z2Impl⟩ := hf1 𝔥 𝔫 T γ _ hγ c2 g1 g2
  have powMemAddSubmonoid : (z : ℚ) ≠ 0 := Int.cast_ne_zero.2 z0
  obtain ⟨v0, ev⟩ : ∃ v0, v0 = (z : ℚ)⁻¹ • aevalIdentity_14 ℚ v := ⟨_, rfl⟩
  obtain ⟨s0, mvPolynomialSubring⟩ : ∃ s0, s0 = (2 : ℚ)⁻¹ • (z : ℚ)⁻¹ • aevalIdentity_14 ℚ S := ⟨_, rfl⟩
  have hs0 : s0.IsSymm := mvPolynomialSubring ▸ ((isSymmInProof_4 m1 (g2.2.1 _ z2Impl)).2.smul _).smul _
  obtain ⟨𝔨, c1⟩ := existsDerivation (isUnitDet_6 (mulMembership_2 prodEqMul (one_mem _) v0 hs0)) 𝔥
  have w1Impl : submatrixIdentity_2 g r ∈ 𝔨 := by
    have := 𝔥.smul_mem (z : ℚ)⁻¹ z2Impl
    rw [mulIdentity_42 _ _ _ _ _ m1, inv_mul_cancel₀ powMemAddSubmonoid, smul_zero] at this
    rwa [c1, mulMembershipIdentity_7 prodEqMul v0 hs0, ev, mvPolynomialSubring, smul_inv_smul₀ two_ne_zero]
  have A1 := (mulMembership_29 prodEqMul modelInProof_3 hs0 c1 hT.1).2 g2
  obtain ⟨-, a2, a3, -⟩ := lieInProof_5 g r _ A1.1
  obtain ⟨t1, -, t3Impl, -⟩ := a3 𝔨 A1.2.1 (𝔨.le_normalizer w1Impl)
  obtain ⟨-, u1, primrecGtUnpair⟩ := (a2 _ _ _ t1).1.1 (t3Impl w1Impl ▸ A1 :)
  obtain ⟨-, uniformBounds_9, spanBound_4⟩ := par 𝔨 𝔥 𝔫 v0 s0 _ hs0 c1 c2 g1 ((((sizeInProof g r).2.2 T hT.1).2.2.1 𝔥 g2).1) (𝔨.le_normalizer w1Impl)
  rw [(injectivePolynomial l2Impl m1 maxLeMaxRightMap hT.1 _ hs0.neg).2.1] at u1
  rw [(injectivePolynomial l2Impl m1 maxLeMaxRightMap hT.1 _ hs0.neg).2.2] at primrecGtUnpair
  obtain ⟨b, b1Impl, b2Impl⟩ := inlBound uniformBounds_9 u1
  obtain ⟨d, mvPolynomialInProof_20⟩ : ∃ d, morGt T = matrixInProof_275 v0 + matrixInProof_275 (aevalIdentity_14 ℚ b) + d := ⟨morGt T - _, (add_sub_cancel _ _).symm⟩
  have d1 : morGt T + matrixInProof_4 (-v0) - matrixInProof_275 (aevalIdentity_14 ℚ b) = d := by rw [mvPolynomialInProof_20, matrixIdentity_339, map_neg]; abel
  have d2 : ∀ i j, |d i j| ≤ _ := fun i j => (congrArg abs ((congrFun (congrFun d1 i) j).symm.trans
    (congrArg ((morGt T + matrixInProof_4 (-v0)) i j - ·) (Rat.cast_intCast (b i j))))).trans_le (b2Impl i j)
  have d3 : (ssImpl T).map re - (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 (v0 + aevalIdentity_14 ℚ b)) d - matrixInProof_4 (s0 + (2 : ℚ)⁻¹ • bkImpl v0 (aevalIdentity_14 ℚ b)) ∈ submoduleMatrix_6 ℝ (subInProof_7 𝔨) := by
    refine Set.mem_of_eq_of_mem ?_ (Submodule.sub_mem _ (submoduleMatrixMembership_4 primrecGtUnpair 1) (Submodule.smul_mem _ (2 : ℝ)⁻¹
      (submoduleMatrixMembership_5 t1.2.2.2 _ (matrixMemSubmoduleMatrix b1Impl) d (d1 ▸ Submodule.sub_mem _ u1 (matrixMemSubmoduleMatrix b1Impl)))))
    rw [one_smul, show ∀ y : subalgebraInProof_3 r ℝ, (ssImpl T + matrixInProof_12 y).map re = (ssImpl T).map re + y from fun _ => rfl, mvPolynomialInProof_20]
    simp only [matrixIdentity_339, map_add, map_neg, matrixIdentity_93, matrixIdentity_221, Rat.cast_inv, Rat.cast_ofNat]
    simp only [reindexIdentity, map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, valueEqZero_72]
    module
  obtain ⟨l, k1Impl, k2Impl⟩ := inlBound spanBound_4 d3
  obtain ⟨v1, aevalEqOptionEquivLeft⟩ : ∃ v1, v1 = v0 + aevalIdentity_14 ℚ b := ⟨_, rfl⟩
  obtain ⟨s1, padEtaleLam_2⟩ : ∃ s1, s1 = s0 + (2 : ℚ)⁻¹ • bkImpl v0 (aevalIdentity_14 ℚ b) + aevalIdentity_14 ℚ l := ⟨_, rfl⟩
  have hs1 : s1.IsSymm := padEtaleLam_2 ▸ (hs0.add ((isSymmInProof_2 _ _ m1).smul _)).add (t1.2.1 _ k1Impl)
  have w2Impl : mulMembership 1 v1 s1 * submatrixIdentity_2 g r * (mulMembership 1 v1 s1)⁻¹ ∈ 𝔥 := by
    have := (c1 _).1 (aMemSubring m1 w1Impl b1Impl (Submodule.smul_mem _ (2 : ℚ) k1Impl))
    rw [mulMembershipEqAdd_2 prodEqMul (one_mem _) v0 hs0, Matrix.one_mul] at this
    rw [mulMembershipIdentity_7 prodEqMul v1 hs1, aevalEqOptionEquivLeft, padEtaleLam_2]
    convert this using 2 <;> module
  have q1Impl : ((2 * z.natAbs ^ 2 : ℕ) : ℚ) = 2 * z ^ 2 := by
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have q0 : 0 < 2 * z.natAbs ^ 2 := by positivity
  obtain ⟨V, lieLeNorm⟩ : ∃ V, matrixInProof_323 ℚ V = ((2 * z.natAbs ^ 2 : ℕ) : ℚ) • v1 := by
    refine ⟨(2 * z) • v + (2 * z ^ 2) • b, ?_⟩
    rw [map_add, map_smul, map_smul, q1Impl, aevalEqOptionEquivLeft, ev]
    show _ • aevalIdentity_14 ℚ v + _ • aevalIdentity_14 ℚ b = _
    match_scalars <;> field_simp
  obtain ⟨W, is⟩ : ∃ W, matrixInProof_323 ℚ W = ((2 * z.natAbs ^ 2 : ℕ) : ℚ) • s1 := by
    refine ⟨z • S + z • (bᵀ * J (Fin g) ℤ * v - vᵀ * J (Fin g) ℤ * b) + (2 * z ^ 2) • l, ?_⟩
    rw [map_add, map_add, map_smul, map_smul, map_smul, matrixEqAevalIdentity_2, q1Impl, padEtaleLam_2, mvPolynomialSubring, ev, reindexIdentity (_ • _), map_smul,
      LinearMap.smul_apply, ← reindexIdentity]
    show _ • aevalIdentity_14 ℚ S + _ + _ • aevalIdentity_14 ℚ l = _
    match_scalars <;> field_simp
  generalize Fintype.card (idealMvPowerSeries_2 g × Fin r) * cardFactorial (idealMvPowerSeries_2 g × Fin r) (fpImpl (N + singleMembership (fn N))) = M1Impl at he d2
  generalize Fintype.card (Fin r × Fin r) * cardFactorial (Fin r × Fin r) (fpImpl (N + singleMembership (fn N))) = M2 at he k2Impl
  have x1 : ∀ i j, |matrixInProof_4 v1 i j| ≤ 1 + M1Impl := fun i j => by
    have : matrixInProof_4 v1 i j = morGt T i j - d i j := by rw [mvPolynomialInProof_20, aevalEqOptionEquivLeft, matrixIdentity_339, map_add]; simp
    rw [this]
    exact (abs_sub _ _).trans (add_le_add (hT.2.2.1 i j) (d2 i j))
  have x2Impl : ∀ i j, |matrixInProof_4 s1 i j| ≤ (1 + M1Impl + M2 + Fintype.card (idealMvPowerSeries_2 g) * (Fintype.card (idealMvPowerSeries_2 g) * ((1 + M1Impl) * M1Impl)) : ℕ) :=
    fun i j => by
    have h1 := abs_le.1 (k2Impl i j)
    have h2 := abs_le.1 (cardAbsSub x1 d2 i j)
    have h3 := abs_le.1 (hT.2.2.2 i j)
    have h4 : matrixInProof_4 s1 i j = matrixInProof_4 (s0 + (2 : ℚ)⁻¹ • bkImpl v0 (aevalIdentity_14 ℚ b)) i j + l i j := by rw [padEtaleLam_2]; simp [matrixInProof_4]
    simp only [← aevalEqOptionEquivLeft, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_apply] at h1
    push_cast
    rw [abs_le]
    constructor <;> linarith [M1Impl.cast_nonneg (α := ℝ)]
  have y0Impl : ∀ Y ≤ 1 + M1Impl + M2 + Fintype.card (idealMvPowerSeries_2 g) * (Fintype.card (idealMvPowerSeries_2 g) * ((1 + M1Impl) * M1Impl)),
      2 * z.natAbs ^ 2 * Y ≤ (N + 2) ^ e := fun Y hY =>
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left z1Impl 2)) hY).trans ((Nat.le_add_right _ _).trans he)
  have hu := isUnitDet_6 (mulMembership_2 prodEqMul (one_mem _) v1 hs1)
  obtain ⟨lieInProof_138, c3Impl⟩ := existsDerivation hu 𝔩
  have submoduleExpSym := (normalizerInProof_2 hu c3Impl _).2 (continuousLinearMapInProof w2Impl)
  obtain ⟨y1Impl, y2, hRLeY⟩ := par lieInProof_138 𝔩 𝔪 v1 s1 N hs1 c3Impl cjImpl hm hN submoduleExpSym
  have maxInProof := (Nat.le_add_left _ _).trans he
  have q2Impl := Nat.cast_ne_zero (R := ℚ).2 q0.ne'
  generalize 2 * z.natAbs ^ 2 = q at q0 q2Impl lieLeNorm is y0Impl
  have subIsSymm : (matrixInProof_323 ℚ W)ᵀ = matrixInProof_323 ℚ W := by
    rw [is]
    exact hs1.smul _
  refine ⟨q, V, W, lieInProof_138, q0, (mul_one q).ge.trans (y0Impl 1 (by omega)), Matrix.ext fun i j => Int.cast_injective (α := ℚ)
      (congrFun (congrFun subIsSymm i) j),
    fun i j => (mulBoundInProof_21 (Y := 1 + M1Impl) lieLeNorm (by exact_mod_cast x1) i j).trans (by exact_mod_cast y0Impl _ (by omega)),
    fun i j => (mulBoundInProof_21 is x2Impl i j).trans (by exact_mod_cast y0Impl _ le_rfl), ?_, submoduleExpSym, fun h => (c3Impl _).2 (subgroupInProof_2 h w2Impl),
    wordInProof y1Impl maxInProof, wordInProof y2 maxInProof, wordInProof hRLeY maxInProof⟩
  rw [← inv_smul_smul₀ q2Impl v1, ← inv_smul_smul₀ q2Impl s1, ← lieLeNorm, ← is] at c3Impl
  exact c3Impl
theorem existsValuationSubringLie (m1 : SubringSubalgebraCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (g r R : ℕ) (d1 : Fintype.card (idealMvPowerSeries_2 g) ≤ R) : ∃ f, valuationSubringInProof 22 R f ∧ ∀ ε 𝔥 B L (𝔨 : Lie (g + r)) (q X : ℕ) (V : subringInProof_9 g r ℚ)
    (W : subalgebraInProof_3 r ℚ), ConstVarSaturationData 𝔥 B L → 0 < q → q ≤ X → IBImpl X V → IBImpl X W → W.IsSymm →
      numberFieldHeight (mulMembership 1 ((q : ℚ)⁻¹ • V) ((q : ℚ)⁻¹ • W)) (mk ε 𝔥 B L) 𝔨 → SubmoduleSpanCondition 𝔥.toSubmodule X → SubmoduleSpanCondition B X → SubmoduleSpanCondition L X →
      SubmoduleSpanCondition 𝔨.toSubmodule (f X) := by
  have n0 := valuationSubringInProof.const R (Fintype.card (idealMvPowerSeries_2 g))
  have i2Impl := (valuationSubringInProof.idImpl R).mul (valuationSubringInProof.idImpl R)
  have i3Impl := (valuationSubringInProof.const R 2).mul (valuationSubringInProof.idImpl R)
  have i4Impl := fun {j f} (h : valuationSubringInProof j R f) => (valuationSubringInProof.const R 2).mul ((n0.pow 2).mul ((valuationSubringInProof.idImpl R).mul h))
  have P := (((((i3Impl.mul (valuationSubringInProof.idImpl R)).mul (valuationSubringInProof.idImpl R)).add (i3Impl.mul (n0.mul i2Impl))).add (i3Impl.mul (i4Impl (valuationSubringInProof.idImpl R)))).add (i4Impl (n0.mul i2Impl))).add
    (i3Impl.mul i3Impl)
  refine ⟨_, (P.add (n0.mul (P.mul (valuationSubringInProof.const R 1)))).mono, fun ε 𝔥 B L 𝔨 q X V W t q0 q1Impl hV hW hs cjImpl s0 s1 s2 A hA => ?_⟩
  have hs' := hs.smul (q : ℚ)⁻¹
  have hu := isUnitDet_6 (mulMembership_2 prodEqMul (one_mem _) ((q : ℚ)⁻¹ • V) hs')
  have hm := ((m1 g r).2.2.2 ε 𝔥 B L t).1
  have q2Impl := Nat.cast_ne_zero (R := ℚ).2 q0.ne'
  have injectiveNeSubmatrix : 1 ≤ X := q0.trans_le q1Impl
  beta_reduce
  generalize hZImpl : 2 * X * X * X + _ + _ + _ + _ = Z
  let N := Submodule.span ℚ {A ∈ 𝔨.toSubmodule | IBImpl (Z + Fintype.card (idealMvPowerSeries_2 g) * (Z * 1)) A}
  let Φ := lieInProof_12 (mulMembership 1 ((q : ℚ)⁻¹ • V) ((q : ℚ)⁻¹ • W)) ∘ₗ subringSubalgebra_2 ℚ m1
  have key : ∀ k : ℕ, k ≤ 1 → (ε = false → (k : ℚ) = 0) → ∀ a ∈ 𝔥, ∀ v ∈ B, ∀ S ∈ L, IBImpl X a → IBImpl X v → IBImpl X S →
      Φ (k, a, v, S) ∈ N := fun k hk hε a ha v hvImpl S hS ia lieLeNorm is => by
    rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ).2 (show 2 * q * q ≠ 0 by positivity))]
    refine Submodule.subset_span ⟨𝔨.smul_mem _ ((cjImpl _).1 ((hm _).2 ⟨k, hε, a, ha, v, hvImpl, S, hS, rfl⟩)), ?_⟩
    have e : ((2 * q * q : ℕ) : ℚ) • Φ (k, a, v, S) = analyticAtIdentity ((2 * q * q * k : ℕ) : ℚ) (((2 * q * q : ℕ) : ℚ) • a)
        (((2 * q * q : ℕ) : ℚ) • v - ((2 * q : ℕ) : ℚ) • (a * V) + ((2 * q * k : ℕ) : ℚ) • V)
        (((2 * q * q : ℕ) : ℚ) • S + ((2 * q : ℕ) : ℚ) • bkImpl V v - bkImpl V (a * V) + ((2 * q * (2 * k) : ℕ) : ℚ) • W) := by
      refine (congrArg _ (mulMembershipEqAdd prodEqMul (one_mem _) _ hs' k (t.1 a ha) v S)).trans ?_
      rw [mulIdentity_42 _ _ _ _ _ m1]
      simp only [inv_one, Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, reindexIdentity, map_smul, LinearMap.smul_apply]
      congr 1
      · push_cast
        ring
      · match_scalars <;> field_simp
      · match_scalars <;> field_simp
    have b1Impl : 2 * q * q * X ≤ 2 * X * X * X := by gcongr
    have b2Impl : 2 * q * q * k ≤ 2 * X * X * X := by gcongr; omega
    have b3Impl : ∀ Y, 2 * q * Y ≤ 2 * X * Y := fun Y => by gcongr
    have b4Impl : 2 * q * (2 * k) * X ≤ 2 * X * (2 * X) := by
      rw [mul_assoc (2 * q), mul_assoc 2 k]
      gcongr
      exact mul_le_of_le_one_left' hk
    have pointSubmoduleLePow : 2 * q * k * X ≤ 2 * X * (2 * X) := le_trans (by gcongr; omega) b4Impl
    have isIntegrallyClosedMvPolynomial := IBImpl.mul (m := idealMvPowerSeries_2 g) ia hV
    rw [e]
    exact cardInProof_88 (by omega) ((ia.smul _).mono (by omega))
      (((((lieLeNorm.smul _).mono b1Impl).intermediateFieldGt ((isIntegrallyClosedMvPolynomial.smul _).mono (b3Impl _))).add ((hV.smul _).mono pointSubmoduleLePow)).mono (by omega))
      ((((((is.smul _).mono b1Impl).add (((cardInProof_84 hV lieLeNorm).smul _).mono (b3Impl _))).intermediateFieldGt (cardInProof_84 hV isIntegrallyClosedMvPolynomial)).add
        ((hW.smul _).mono b4Impl)).mono (by omega))
  rw [← mulEqA hu A] at hA ⊢
  obtain ⟨c, hc, a, ha, v, hvImpl, S, hS, e⟩ := (hm _).1 ((cjImpl _).2 hA)
  have mvPolynomialInProof := key 0 zero_le_one fun _ => Nat.cast_zero
  have : Φ (c • (1, 0, 0, 0) + (0, a, 0, 0) + (0, 0, v, 0) + (0, 0, 0, S)) ∈ N := by
    rw [map_add, map_add, map_add, map_smul]
    refine N.add_mem (N.add_mem (N.add_mem ?_ ?_) ?_) ?_
    · cases ε
      · rw [hc rfl, zero_smul]
        exact N.zero_mem
      · exact N.smul_mem _ (key 1 le_rfl nofun 0 𝔥.zero_mem 0 B.zero_mem 0 L.zero_mem matrixInProof_295 matrixInProof_295 matrixInProof_295)
    · exact N.span_eq.le (push s0 (Φ ∘ₗ .inr ℚ _ _ ∘ₗ .inl ℚ _ _)
        (fun Z h1 h2 => mvPolynomialInProof _ h2 0 B.zero_mem 0 L.zero_mem ⟨Z, h1, rfl⟩ matrixInProof_295 matrixInProof_295) a ha)
    · exact N.span_eq.le (push s1 (Φ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _ ∘ₗ .inl ℚ _ _)
        (fun Z h1 h2 => mvPolynomialInProof 0 𝔥.zero_mem _ h2 0 L.zero_mem matrixInProof_295 ⟨Z, h1, rfl⟩ matrixInProof_295) v hvImpl)
    · exact N.span_eq.le (push s2 (Φ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _)
        (fun Z h1 h2 => mvPolynomialInProof 0 𝔥.zero_mem 0 B.zero_mem _ h2 matrixInProof_295 matrixInProof_295 ⟨Z, h1, rfl⟩) S hS)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, zero_add, smul_eq_mul, mul_one] at this
  rw [e]
  exact this
theorem existsValuationSubringLie_2 (l2Impl : TendstoFilterCondition) (m1 : SubringSubalgebraCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (modelInProof : DetMatrixCondition) (modelInProof_3 : SubDerivationCondition) (lieInProof_5 : IsSymmSubDepCondition) (g r : ℕ) {c : ℝ} (R : ℕ)
    (d1 : Fintype.card (idealMvPowerSeries_2 g) ≤ R) (ms : ∃ e, Le 55 R e ∧ LieSubringCondition_3 g r c e) :
    ∃ f, valuationSubringInProof 58 R f ∧ ∀ (𝔩 : Lie (g + r)) T N, MorGtSubmoduleCondition c T → TotalDegreeCondition 𝔩 N → SubSubmoduleCondition 𝔩 T → (IntegralIdentityLogCondition 𝔩 T → SubmoduleSpanCondition 𝔩.toSubmodule (f N)) ∧
      ∃ lieInProof_138 : Lie (g + r), SubmoduleSpanCondition lieInProof_138.toSubmodule (f N) ∧ lieInProof_138 ≤ 𝔩 ∧ SubSubmoduleCondition lieInProof_138 T ∧ submoduleSubmodule lieInProof_138 T = submoduleSubmodule 𝔩 T ∧
        ∀ 𝔲, detNeAlgebraMap g 𝔲 ≤ 𝔩 → detNeAlgebraMap g 𝔲 ≤ lieInProof_138 := by
  obtain ⟨e, heImpl, he⟩ := ms
  obtain ⟨f, pf, hf⟩ := existsValuationSubringLie m1 prodEqMul g r R d1
  refine ⟨_, (pf.comp ⟨e, heImpl, fun _ => le_rfl⟩).mono, fun 𝔩 T N hT hS hN => ?_⟩
  obtain ⟨q, v, s, 𝔨, q0, q1Impl, hs, hvImpl, hs', cjImpl, hw, hA, s0, s1, s2⟩ := he 𝔩 T N hT hN hS
  have natDegreeEqEval := mulMembership_2 prodEqMul (one_mem _) ((q : ℚ)⁻¹ • aevalIdentity_14 ℚ v) ((hs.map (Int.cast : ℤ → ℚ)).smul (q : ℚ)⁻¹)
  have hu := isUnitDet_6 natDegreeEqEval
  obtain ⟨pq', dvdRflAlg, -, h6Impl⟩ := modelInProof_3 g r _ natDegreeEqEval
  have n1 := (((modelInProof_3 g r _ pq').2.2.2 _ _ (derivationInProof_5 hu cjImpl)).2.2 T hT.1).1 hN
  obtain ⟨-, -, a3, -⟩ := lieInProof_5 g r _ n1.1
  obtain ⟨t1, t2, t3Impl, univPiFinset⟩ := a3 𝔨 n1.2.1 hw
  obtain ⟨n2Impl, w1Impl, -⟩ := univPiFinset n1
  have key := fun ε 𝔪 c => hf ε _ _ _ 𝔪 q _ _ _ t1 q0 q1Impl ⟨v, by exact_mod_cast hvImpl, rfl⟩ ⟨s, by exact_mod_cast hs', rfl⟩
    (hs.map _) c s0 s1 s2
  obtain ⟨lieInProof_138, c2⟩ := existsExistsDerivationIsUnitNonsing hu (mk false (valuationBound_7 𝔨) (valuationEqOne_3 𝔨) (subInProof_7 𝔨))
  obtain ⟨hm, e0, e1, e2⟩ := (m1 g r).2.2.2 false _ _ _ t1
  have w2Impl := ((a3 _ n2Impl.2.1 (normalizerMembership m1 t1 false)).2.2.2 n2Impl).2.1
  rw [e0, e1, e2, ← w1Impl] at w2Impl
  have b1Impl := (h6Impl _ _ c2).2.2 _ n1.1
  have b2Impl := ((h6Impl _ _ cjImpl).2.2 _ n1.1).2.2.1
  rw [tIdentity_7 l2Impl modelInProof modelInProof_3 natDegreeEqEval hT.1] at b1Impl b2Impl
  refine ⟨fun h => key true 𝔩 (t3Impl (hA h) ▸ cjImpl :), lieInProof_138, key false lieInProof_138 c2, (iffDerivationMatrix hu c2 cjImpl).1 t2, b1Impl.1 n2Impl,
    by rw [← b1Impl.2.2.1, w2Impl, b2Impl], fun 𝔲 h => (iffDerivationMatrix hu (dvdRflAlg 𝔲) c2).1 fun A hA => ?_⟩
  obtain ⟨S, -, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
  exact (hm _).2 ⟨0, fun _ => rfl, 0, zero_mem _, 0, zero_mem _, S, (iffSubmoduleSpanLe m1).2 ((iffDerivationMatrix hu (dvdRflAlg 𝔲) cjImpl).2 h hA), rfl⟩
theorem hcAddBound (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (addBound_3 : LieSubmoduleCondition) (s1 : matrixInProof_59) (s3Impl : NumberFieldIndepConditionCondition) (m1 : SubringSubalgebraCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition) (modelInProof : DetMatrixCondition) (sizeInProof : LieIntegralBoundCondition)
    (modelInProof_3 : SubDerivationCondition) (lieInProof_5 : IsSymmSubDepCondition) : ContainsSpecialLinearLieCondition_4 := fun g r _ hc R₀ hB hg hr hc' =>
  (existsSubalgebraValuationIdentity l1 l2Impl addBound_3 s1 s3Impl m1 prodEqMul maxLeMaxRightMap modelInProof sizeInProof modelInProof_3 lieInProof_5 g r hc R₀ hB hg hr hc' _ le_rfl).imp fun _ h => ⟨SiegelOptimalBounds.polynomialIdentity_2 hB h.1.mono, h.2⟩
theorem hcSubalgebra (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (addBound_3 : LieSubmoduleCondition) (s1 : matrixInProof_59) (s3Impl : NumberFieldIndepConditionCondition) (m1 : SubringSubalgebraCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition)
    (modelInProof : DetMatrixCondition) (sizeInProof : LieIntegralBoundCondition) (modelInProof_3 : SubDerivationCondition) (lieInProof_5 : IsSymmSubDepCondition) : ContainsSpecialLinearLieCondition := by
  intro g r c hc R₀ hB hg hr hc'
  have hd : subalgebraInProof_5 g r (E 9 R₀) := subalgebraInProof_51 hB hg hr (SiegelOptimalBounds.monotoneNatOfLeSuccXBoundLe (by decide) _)
  obtain ⟨f, pf, hf⟩ := existsValuationSubringLie_2 l2Impl m1 prodEqMul modelInProof modelInProof_3 lieInProof_5 g r _ hd.1
    (existsSubalgebraValuationIdentity l1 l2Impl addBound_3 s1 s3Impl m1 prodEqMul maxLeMaxRightMap modelInProof sizeInProof modelInProof_3 lieInProof_5 g r hc R₀ hB hg hr hc' _ le_rfl)
  obtain ⟨e, heImpl, he⟩ := (valuationSubringCardFactorial _ (idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r)) hd.2.2.2.2.2).comp pf
  refine ⟨e, SiegelOptimalBounds.polynomialIdentity_2 hB (heImpl.mono (by decide)), fun 𝔥 T N hT hA hS => ?_⟩
  obtain ⟨h, l, D, h1, h2, h3, h4⟩ := evalIdentity_3 ((hf 𝔥 T N hT hS (((sizeInProof g r).2.2 T hT.1).2.2.1 𝔥 hA).1).1 hA)
  have b : (cardFactorial (idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r)) (f N) : ℤ) ≤ (N + 2) ^ e := by exact_mod_cast he N
  have e1 : ∀ B : matrixSymplecticGroup (g + r) ℤ, toC (derivationInProof B) = aevalIdentity_14 ℂ B := aevalIdentityIdentity_33 ℂ
  have k1Impl : Submodule.span ℂ (Set.range fun k => aevalIdentity_14 ℂ (h k)) ≤ integralBound 𝔥 := Submodule.span_le.2
    (Set.range_subset_iff.2 fun k => Submodule.subset_span ⟨_, h3 k, e1 _⟩)
  have k2Impl : ∀ Y, (∀ k, matrixInProof_208 ℂ (aevalIdentity_14 ℂ (l k)) ⬝ᵥ matrixInProof_208 ℂ Y = 0) → Y ∈ Submodule.span ℂ (Set.range fun k => aevalIdentity_14 ℂ (h k)) :=
    fun Y hY => by
      rw [← Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℂ).2 h1), (h4 ℂ Y).2 hY]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  simp only [e1]
  exact ⟨h, fun k => (l k)ᵀ, fun k i j => ⟨(h2 k i j).1.trans b, (h2 k j i).2.trans b⟩,
    le_antisymm (fun Y hY => k2Impl Y ((h4 ℂ Y).1 hY)) k1Impl, fun Y => ⟨fun hY k => (traceIdentity_9 _ _).symm.trans ((h4 ℂ Y).1 hY k),
      fun hY => k1Impl (k2Impl Y fun k => (traceIdentity_9 _ _).trans (hY k))⟩⟩
end OptimalSubvarieties.PolynomialBounds
