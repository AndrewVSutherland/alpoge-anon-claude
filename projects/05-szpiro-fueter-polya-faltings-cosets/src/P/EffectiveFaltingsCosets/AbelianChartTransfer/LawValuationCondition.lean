module
public import P.EffectiveFaltingsCosets.AbelianChartTransfer.MvPolynomialIffEtaleCoordinates
public import P.EffectiveFaltingsCosets.AbelianChartTransfer.Box
public import P.EffectiveFaltingsCosets.AbelianChartTransfer.AevalIdentity
public import P.EffectiveFaltingsCosets.AbelianChartTransfer.CoeffHeightLePow
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial Module Arithmetic.AmpleCotangent Arithmetic.V.EffectiveForm

namespace CorollariesLogCotangentCondition_13

variable {k : Type} [Field k] {r : ℕ}

private theorem aevalEqAlgebraMap_2 {R T σ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : σ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegImpl]
  ring

private theorem logValueEqAeval_4 {L : Type} [Field L] [Algebra k L] {M : ℕ} {c : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hc : ∀ l, (c l).IsHomogeneous M) (b : Fin (r + 1)) {x : Fin (r + 1) → L} (hb : x b ≠ 0)
    (hradImpl : logValue M c ∅ b x x = 0) (y : Fin (r + 1) → L) :
    logValue M c ∅ b x y =
      ∑ l, aeval (fun j => x j / x b) (c l) * ((y l * x b - x l * y b) / x b ^ 2) := by
  have hx : x = x b • fun j => x j / x b := funext fun j => by
    simp only [Pi.smul_apply, smul_eq_mul]; field_simp
  have logHeightLeFinrank : ∀ l, aeval x (c l) = x b ^ M * aeval (fun j => x j / x b) (c l) := fun l => by
    conv_lhs => rw [hx]
    exact aevalEqAlgebraMap_2 (hc l) _ _
  simp only [logValue, Finset.notMem_empty, if_false, mul_one] at hradImpl ⊢
  rw [div_eq_zero_iff, or_iff_left (pow_ne_zero _ hb)] at hradImpl
  simp only [logHeightLeFinrank] at hradImpl ⊢
  have hrad' : ∑ l, aeval (fun j => x j / x b) (c l) * x l = 0 := by
    have : ∑ l, x b ^ M * aeval (fun j => x j / x b) (c l) * x l =
        x b ^ M * ∑ l, aeval (fun j => x j / x b) (c l) * x l := by
      rw [Finset.mul_sum]; simp only [mul_assoc]
    rw [this, mul_eq_zero, or_iff_right (pow_ne_zero _ hb)] at hradImpl
    exact hradImpl
  have hsplit : ∑ l, aeval (fun j => x j / x b) (c l) * ((y l * x b - x l * y b) / x b ^ 2) =
      (∑ l, aeval (fun j => x j / x b) (c l) * y l) / x b -
        y b / x b ^ 2 * ∑ l, aeval (fun j => x j / x b) (c l) * x l := by
    rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    field_simp
  rw [hsplit, hrad', mul_zero, sub_zero, Finset.sum_div]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  field_simp
  ring

private theorem tangentGtPow {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (hρ : Homogeneous ρ) {L : Type}
    [Field L] [Algebra k L] {x y : Fin (r + 1) → L} (h : Tangent ρ x y) {b : Fin (r + 1)} (hb : x b ≠ 0) :
    Tangent ρ (fun j => x j / x b) (fun l => (y l * x b - x l * y b) / x b ^ 2) := by
  obtain ⟨hx0, hx⟩ := h
  have hsx : (fun j => x j / x b) = (x b)⁻¹ • x := funext fun j => by
    simp only [Pi.smul_apply, smul_eq_mul]; field_simp
  refine ⟨fun h0 => hb ?_, fun i => ?_⟩
  · have := congrFun h0 b
    simpa [hb] using this
  obtain ⟨e, he⟩ := hρ i
  have hAddEqC : ∑ l, x l * aeval x (pderiv l (ρ i)) = e * aeval x (ρ i) := by
    have := congrArg (aeval x) he.sum_X_mul_pderiv
    simpa [map_sum, nsmul_eq_mul] using this
  refine ⟨?_, ?_⟩
  · rw [hsx, aevalEqAlgebraMap_2 he, (hx i).1, mul_zero]
  · have hd : ∀ l, (pderiv l (ρ i)).IsHomogeneous (e - 1) := fun l => he.pderiv (i := l)
    have hs : ∀ l, aeval (fun j => x j / x b) (pderiv l (ρ i)) = (x b)⁻¹ ^ (e - 1) * aeval x (pderiv l (ρ i)) :=
      fun l => by rw [hsx, aevalEqAlgebraMap_2 (hd l)]
    simp only [hs]
    have h1 := (hx i).2
    have h2 : ∑ l, x l * aeval x (pderiv l (ρ i)) = 0 := by rw [hAddEqC, (hx i).1, mul_zero]
    have : ∑ l, (y l * x b - x l * y b) / x b ^ 2 * ((x b)⁻¹ ^ (e - 1) * aeval x (pderiv l (ρ i))) =
        (x b)⁻¹ ^ (e - 1) / x b * ∑ l, y l * aeval x (pderiv l (ρ i)) -
          (x b)⁻¹ ^ (e - 1) * y b / x b ^ 2 * ∑ l, x l * aeval x (pderiv l (ρ i)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      field_simp
    rw [this, h1, h2, mul_zero, mul_zero, sub_zero]

private theorem valueEqLogValue {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : LogForms ρ) {L : Type}
    [Field L] [Algebra k L] {o : Fin (r + 1)} {x : Fin (r + 1) → L} (hx : ω.AevalCondition o x) (a : Fin ω.g) (D : L → L) :
    ω.value a o x D = logValue ω.M (ω.c a o) ∅ o x (fun l => D (x l)) := by
  simp [LogForms.value, logValue, hx.2.1]

private theorem mvPolynomialIdentity_9 {L : Type} [Field L] [Algebra k L] (D : Derivation k L L) (x : Fin (r + 1) → L)
    (p : MvPolynomial (Fin (r + 1)) k) : D (aeval x p) = ∑ l, D (x l) * aeval x (pderiv l p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, Finset.mul_sum, pderiv_X,
      Pi.single_apply, map_add, mul_add, Finset.sum_add_distrib]
    simp [apply_ite, mul_comm, mul_left_comm]

private theorem arithmeticGt_8 {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {L : Type} [Field L] [Algebra k L]
    {x : Fin (r + 1) → L} (hx : x ≠ 0) (h : ∀ i, aeval x (ρ i) = 0) (D : Derivation k L L) :
    Tangent ρ x (fun l => D (x l)) :=
  ⟨hx, fun i => ⟨h i, by rw [← mvPolynomialIdentity_9, h i, map_zero]⟩⟩

end CorollariesLogCotangentCondition_13

open CorollariesLogCotangentCondition_13 in
theorem lawValuationCondition : CorollariesLogCotangentCondition_13 := by
  intro hconvInProof hT G G' hJImpl arithmeticSubmoduleMatrix_88 cardCondition_61 modelCondition_11 S hΛ K _ _ o ζ hζ g m n θ ρ₁ law hθ hex hmn hSizeLePow hdefImpl hLogEqS hls hPowEqMatrix
  classical
  have hG : ValuationCondition G := hJImpl.1
  have liftInProof_39 : Lift G G' := ClosedConditionDimCondition.lift (i := 0) hJImpl
  have hint : ∀ {L : Type} [Field L] (y : Fin (S.r + 1) → L), y ≠ 0 → Interior S.ω.Λ y := fun y hy => by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hy
    exact ⟨b, hΛ b, hb⟩
  have hZImpl : ∀ y : Fin (S.r + 1) → S.E, y ≠ 0 → (∀ i, aeval y (ρ₁ i) = 0) → ∃ P : S.G.Point S.E, P.SrcCompatAevalIffTgtData y :=
    fun y hy0 hy => LogForms.Point.existsPoint S.homogeneous ((aevalIff_36 S hΛ hSizeLePow hdefImpl hy0).2 hy) (hint y hy0)
  have hTotalDegreeIdentity_8 : ∀ i, (ρ₁ i).totalDegree ≤ g := fun i => by
    obtain ⟨q, hq, he⟩ := hLogEqS i
    rw [← he]
    exact (GCondition_6.specialiseLeTotalDegree θ q).trans hq.1
  have wittVectorLaw : ∀ j l, (law j l).totalDegree ≤ g := fun j l => by
    obtain ⟨q, hq, he⟩ := hls j l
    rw [← he]
    exact (mvPolynomialLeTotalDegree_4 θ q).trans hq.1
  obtain ⟨c, hMulLeJ, hcb⟩ := cardCondition_61 S g m n ρ₁ law hΛ hSizeLePow hZImpl (fun P Q x y _ _ hP hQ => hPowEqMatrix P Q x y hP hQ) hmn hTotalDegreeIdentity_8
    wittVectorLaw
  set A := G^[2] g with hA
  have encodeInProof_10 : G g + 2 ≤ A := hG.addBound_4 (G g)
  have hgA : g + 2 ≤ A := (hG.addBound_4 g).trans (hG.addBound_4 (G g) |>.trans' (by omega))
  have hA2 : (2 : ℝ) ≤ A := by exact_mod_cast (by omega : 2 ≤ A)
  have hfin : finrank ℚ S.k ≤ g := finrankBound_9 hθ hex
  have hrgImpl : S.r ≤ g := by omega
  have hsum := coeffHeightLePow hG arithmeticSubmoduleMatrix_88.2.2.2.2.2.2.1 hθ hex hmn hLogEqS hls
  have hc1 : ∀ i b l, coeffHeight (c i b l) ≤ (A : ℝ) ^ (A + 13) := fun i b l => by
    refine (hcb i b l).2.trans ?_
    calc (G g : ℝ) * _ ≤ (G g : ℝ) * (A : ℝ) ^ (A + 12) := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
      _ ≤ (A : ℝ) * (A : ℝ) ^ (A + 12) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : G g ≤ A)) (by positivity)
      _ = (A : ℝ) ^ (A + 13) := by ring
  obtain ⟨c', hHcRow, hLogHeightBound, framesInProof_11⟩ :=
    logValueDistinct c (G g) ((A : ℝ) ^ (A + 13)) (by positivity) (fun i b l => (hcb i b l).1) hc1
  set g₂ := G^[5] g with hg₂
  have frameInProof_4 : A ≤ G^[4] g := hG.powLeSize (by norm_num) le_rfl
  have hexpImpl : A + A + 15 ≤ G^[4] g := by
    have h1 : A + A ≤ G^[3] g := hG.add_memInProof (i := 2) le_rfl le_rfl
    have h2 : 15 ≤ G^[3] g := le_trans (by norm_num) (hG.up (hG.powBoundInProof_7 g) (by norm_num : 2 ≤ 3))
    exact hG.add_memInProof (i := 3) h1 h2
  have hpowImpl : A ^ (A + A + 15) ≤ g₂ := hG.derivIdealSheafIterate_pow_le (i := 4) frameInProof_4 hexpImpl
  have hLeRflIdentity_27 : A ≤ g₂ := hG.powLeSize (by norm_num) le_rfl
  have hCoeffHeightIdentity : ∀ i b l, coeffHeight (c' i b l) ≤ g₂ := fun i b l => by
    refine (hLogHeightBound i b l).trans ?_
    have hr2Impl : ((S.r + 2 : ℕ) : ℝ) ≤ A := by exact_mod_cast (by omega : S.r + 2 ≤ A)
    have hG2Impl : ((G g + 2 : ℕ) : ℝ) ^ (S.r + 1) ≤ (A : ℝ) ^ A :=
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast encodeInProof_10) _).trans
        (pow_le_pow_right₀ (by linarith) (by omega))
    have hf : (A : ℝ) ^ (A + 13) + finrank ℚ S.k ≤ (A : ℝ) ^ (A + 14) := by
      have : (finrank ℚ S.k : ℝ) ≤ (A : ℝ) ^ (A + 13) :=
        (by exact_mod_cast (by omega : finrank ℚ S.k ≤ A) : (finrank ℚ S.k : ℝ) ≤ A).trans
          (le_self_pow₀ (by linarith) (by omega))
      calc _ ≤ 2 * (A : ℝ) ^ (A + 13) := by linarith
        _ ≤ (A : ℝ) * (A : ℝ) ^ (A + 13) := mul_le_mul_of_nonneg_right hA2 (by positivity)
        _ = _ := by ring
    calc ((S.r : ℝ) + 2) * ((G g : ℝ) + 2) ^ (S.r + 1) * ((A : ℝ) ^ (A + 13) + finrank ℚ S.k)
        ≤ (A : ℝ) * (A : ℝ) ^ A * (A : ℝ) ^ (A + 14) := by
          push_cast at hr2Impl hG2Impl
          gcongr
      _ = (A : ℝ) ^ (A + A + 15) := by ring
      _ ≤ g₂ := by exact_mod_cast hpowImpl
  have hTotalDegreeIdentity_2 : ∀ i b l, (c' i b l).totalDegree ≤ g₂ := fun i b l =>
    (hHcRow i b l).totalDegree_le.trans (by omega)
  obtain ⟨N, inlInr, hN⟩ := modelCondition_11 g₂ S.k θ S.r hθ (by
    obtain ⟨H, hH0, boundedDegree_138, hHe⟩ := hex
    exact ⟨H, hH0, GCondition_6.boundedDegree (by omega) boundedDegree_138, hHe⟩) (by omega)
  have hInlInrDistinct : (N : S.k) ≠ 0 := Nat.cast_ne_zero.2 inlInr
  obtain ⟨κ, μ, hCase⟩ := aevalIdentity_282 hconvInProof hT S hΛ hζ hSizeLePow hdefImpl hMulLeJ
  let c'' : Fin (S.r + 1) → Fin (S.r + 1) → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k :=
    fun i b l => C (N : S.k) * c' i b l
  have hvalImpl : ∀ (L : Type) [Field L] [Algebra S.k L] (x y : Fin (S.r + 1) → L) i b, x b ≠ 0 →
      logValue (G g + 1) (c'' i b) ∅ b x y = algebraMap S.k L N *
        ∑ l, aeval (fun j => x j / x b) (c i b l) * ((y l * x b - x l * y b) / x b ^ 2) := by
    intro L _ _ x y i b hb
    rw [← framesInProof_11 L x y i b hb]
    simp only [logValue, c'', map_mul, aeval_C, Finset.notMem_empty, if_false, mul_one]
    rw [← mul_div_assoc, Finset.mul_sum]
    simp only [mul_assoc]
  have hν : ∀ (L : Type) [Field L] [Algebra S.k L] (x y : Fin (S.r + 1) → L) b, Tangent ρ₁ x y → x b ≠ 0 → ∀ i,
      logValue (G g + 1) (c'' i b) ∅ b x y =
        ∑ a, algebraMap S.k L (N * κ i a) * logValue S.ω.M (S.ω.c a b) ∅ b x y := by
    intro L _ _ x y b h hb i
    have hS := tangentInProof_4 S hdefImpl h
    have hradImpl : ∀ a, logValue S.ω.M (S.ω.c a b) ∅ b x x = 0 := fun a => by
      have := S.ω.radial L x (fun i => (hS.2 i).1) (hint x hS.1) a b hb
      rwa [hΛ b] at this
    obtain ⟨h1, -⟩ := hCase L _ _ b (tangentGtPow hSizeLePow h hb) (div_self hb) (by ring)
    rw [hvalImpl L x y i b hb, h1 i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [logValueEqAeval_4 (S.ω.homogeneous a b) b hb (hradImpl a) y, map_mul, map_natCast]
    ring
  have hω : ∀ (L : Type) [Field L] [Algebra S.k L] (x y : Fin (S.r + 1) → L) b, Tangent ρ₁ x y → x b ≠ 0 → ∀ a,
      logValue S.ω.M (S.ω.c a b) ∅ b x y =
        ∑ i, algebraMap S.k L (μ a i / N) * logValue (G g + 1) (c'' i b) ∅ b x y := by
    intro L _ _ x y b h hb a
    have hS := tangentInProof_4 S hdefImpl h
    have hradImpl : logValue S.ω.M (S.ω.c a b) ∅ b x x = 0 := by
      have := S.ω.radial L x (fun i => (hS.2 i).1) (hint x hS.1) a b hb
      rwa [hΛ b] at this
    obtain ⟨-, h2⟩ := hCase L _ _ b (tangentGtPow hSizeLePow h hb) (div_self hb) (by ring)
    rw [logValueEqAeval_4 (S.ω.homogeneous a b) b hb hradImpl y, h2 a]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hvalImpl L x y i b hb, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hInlInrDistinct]
  let ω₁ : LogForms ρ₁ :=
    { M := G g + 1
      g := S.r + 1
      c := c''
      Λ := fun _ => ∅
      homogeneous := fun a b l => (hHcRow a b l).C_mul _
      unit := fun _ _ _ _ _ _ _ _ l hl => absurd hl (Finset.notMem_empty l)
      radial := fun L _ _ x _ _ a b hb => by
        show logValue (G g + 1) (c'' a b) ∅ b x x = 0
        rw [hvalImpl L x x a b hb]
        simp
      glue := fun L _ _ x y h _ a b b' hb hb' => by
        show logValue (G g + 1) (c'' a b) ∅ b x y = logValue (G g + 1) (c'' a b') ∅ b' x y
        rw [hν L x y b h hb a, hν L x y b' h hb' a]
        refine Finset.sum_congr rfl fun a' _ => ?_
        have hS := tangentInProof_4 S hdefImpl h
        have := S.ω.glue L x y hS (hint x hS.1) a' b b' hb hb'
        rw [hΛ b, hΛ b'] at this
        rw [this] }
  have hchart : ∀ {L : Type} [Field L] [Algebra S.k L] {o' : Fin (S.r + 1)} {x : Fin (S.r + 1) → L},
      ω₁.AevalCondition o' x → S.ω.AevalCondition o' x ∧ x ≠ 0 := fun {L} _ _ {o'} {x} hx => by
    have hx0 : x ≠ 0 := fun h0 => by simpa [h0] using hx.2.1
    exact ⟨⟨hΛ o', hx.2.1, (aevalIff_36 S hΛ hSizeLePow hdefImpl hx0).2 hx.2.2⟩, hx0⟩
  have arithmeticCondition_167 : ∀ (L : Type) [Field L] [Algebra S.k L] (o' : Fin (S.r + 1)) (x : Fin (S.r + 1) → L),
      ω₁.AevalCondition o' x → ∀ D : Derivation S.k L L,
      (∀ i, ω₁.value i o' x D = ∑ a, algebraMap S.k L (N * κ i a) * S.ω.value a o' x D) ∧
      ∀ a, S.ω.value a o' x D = ∑ i, algebraMap S.k L (μ a i / N) * ω₁.value i o' x D := by
    intro L _ _ o' x hx D
    obtain ⟨hxS, hx0⟩ := hchart hx
    have ht := arithmeticGt_8 hx0 hx.2.2 D
    have hb : x o' ≠ 0 := by rw [hx.2.1]; exact one_ne_zero
    refine ⟨fun i => ?_, fun a => ?_⟩
    · rw [valueEqLogValue ω₁ hx, hν L x _ o' ht hb i]
      simp only [valueEqLogValue S.ω hxS]
    · rw [valueEqLogValue S.ω hxS, hω L x _ o' ht hb a]
      exact Finset.sum_congr rfl fun i _ =>
        congrArg (fun t => algebraMap S.k L (μ a i / N) * t) (valueEqLogValue ω₁ hx i D).symm
  have hspanImpl : ω₁.ValuationIdentityElimCondition := fun L _ _ o' x hx D hD l =>
    S.spanning L o' x (hchart hx).1 D (fun a => by rw [(arithmeticCondition_167 L o' x hx D).2 a]; simp [hD]) l
  have hclosed : ω₁.Closed := fun L _ _ o' x hx i D D' => by
    have hsmulImpl : ∀ (E : Derivation S.k L L) (u : S.k) (t : L), E (algebraMap S.k L u * t) = algebraMap S.k L u * E t :=
      fun E u t => by rw [← Algebra.smul_def, E.map_smul, Algebra.smul_def]
    rw [(arithmeticCondition_167 L o' x hx D').1 i, (arithmeticCondition_167 L o' x hx D).1 i, (arithmeticCondition_167 L o' x hx ⁅D, D'⁆).1 i, map_sum, map_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hsmulImpl, hsmulImpl, ← mul_sub, S.closed L o' x (hchart hx).1 a D D']
  obtain ⟨G₁, e, hLaw_3, he⟩ := mvPolynomialIffEtaleCoordinates S hΛ hSizeLePow hdefImpl law hPowEqMatrix ω₁ (fun _ => rfl) (fun a a' => N * κ a a')
    (fun L _ _ o' x hx a D => (arithmeticCondition_167 L o' x hx D).1 a)
  have hgen : ω₁.IntermediateFieldAdjoinCondition_4 o ζ := by
    obtain ⟨⟨-, hIdealIdentity_8, hAevalEqSubtype⟩, hadj, hspImpl⟩ := hζ
    have hValueNonneg_2 : ζ ≠ 0 := fun h0 => by simp [h0] at hIdealIdentity_8
    refine ⟨⟨rfl, hIdealIdentity_8, (aevalIff_36 S hΛ hSizeLePow hdefImpl hValueNonneg_2).1 hAevalEqSubtype⟩, hadj, fun L _ _ P q m' hq hq0Impl => ?_⟩
    exact hspImpl L ⟨P.1, (aevalIff_36 S hΛ hSizeLePow hdefImpl P.1.rep_nonzero).2 P.2.1, hint _ P.1.rep_nonzero⟩ q m' hq hq0Impl
  have hDerivativeIdentity_2 : ∀ {x : ℕ}, x ≤ A → x ≤ G' g := fun hx => liftInProof_39.le (i := 2) hx (by norm_num)
  refine ⟨ω₁, G₁, e, hspanImpl, hclosed, fun _ => rfl, ⟨hθ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hgen, he⟩
  · obtain ⟨H, hH0, boundedDegree_138, hHe⟩ := hex
    exact ⟨H, hH0, GCondition_6.boundedDegree (hDerivativeIdentity_2 (by omega)) boundedDegree_138, hHe⟩
  · simpa using hDerivativeIdentity_2 (by omega)
  · exact hDerivativeIdentity_2 (by omega)
  · exact hDerivativeIdentity_2 (x := G g + 1) (by omega)
  · exact hDerivativeIdentity_2 (x := S.r + 1) (by omega)
  · intro i
    obtain ⟨q, hq, he⟩ := hLogEqS i
    exact ⟨q, GCondition_6.boundedDegree (hDerivativeIdentity_2 (by omega)) hq, he⟩
  · intro a b l
    obtain ⟨q, hq, he⟩ := hN (c' a b l) (hTotalDegreeIdentity_2 a b l) (hCoeffHeightIdentity a b l)
    exact ⟨q, GCondition_6.boundedDegree (liftInProof_39.le (i := 6) le_rfl (by norm_num)) hq, he⟩
  · exact hLaw_3 (fun P => ∃ q, Bounded g q ∧ aeval (fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (C θ) X) q = P) hls

end Corollaries.LogCotangent
