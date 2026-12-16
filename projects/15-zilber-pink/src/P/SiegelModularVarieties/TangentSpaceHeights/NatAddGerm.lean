import P.SiegelModularVarieties.TangentSpaceHeights.PosLogRow
import P.SiegelModularVarieties.LieNormalizers.TU
import P.SiegelModularVarieties.TangentSpaceHeights.ImpUnfold
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.AffineHeightSubfieldCondition
open Matrix Complex SiegelModularVarieties Filter Topology
open Real (posLog)
open MvPolynomial (aeval)
variable {g r M : ℕ}

def comapIffValuation_3 (o : Ox r) : Fin r → ℂ := fun j => (inlIdentity o j : ℂ)
def valueNonpos (T : Pt (g + r)) (o : Ox r) : Fin g → ℂ := zzImpl T *ᵥ comapIffValuation_3 o
def atTopElim (S : Pt r) (o : Ox r) : ℂ := comapIffValuation_3 o ⬝ᵥ S *ᵥ comapIffValuation_3 o / 2
def oneIdentity_25 (T : Pt (g + r)) (o : Ox r) : ℂ := atTopElim (T.submatrix (Fin.natAdd g) (Fin.natAdd g)) o

theorem distBound_4 {T : Pt (g + r)} (h : T.IsSymm) (p : Fin g → ℂ) (q : Fin r → ℂ) :
    Fin.append p q ⬝ᵥ T *ᵥ Fin.append p q = p ⬝ᵥ rankLeMinpoly T *ᵥ p + 2 * (p ⬝ᵥ zzImpl T *ᵥ q) +
      q ⬝ᵥ T.submatrix (Fin.natAdd g) (Fin.natAdd g) *ᵥ q := by
  have e : ∑ i, q i * ∑ j, T (Fin.natAdd g i) (Fin.castAdd r j) * p j =
      ∑ j, p j * ∑ i, T (Fin.castAdd r j) (Fin.natAdd g i) * q i := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [h.apply (Fin.castAdd r j)]; ring
  simp only [dotProduct, mulVec, Fin.sum_univ_add, Fin.append_left, Fin.append_right, mul_add, Finset.sum_add_distrib,
    rankLeMinpoly, zzImpl, submatrix_apply, e]
  ring
theorem appendIdentity_4 (p b : Fin g → ℂ) (q : Fin r → ℂ) : Fin.append p q ⬝ᵥ Fin.append b 0 = p ⬝ᵥ b := by
  simp [dotProduct, Fin.sum_univ_add]
theorem term {T : Pt (g + r)} (h : T.IsSymm) {u a b : Fin (g + r) → ℂ} {p a' b' : Fin g → ℂ} {q : Fin r → ℂ}
    (hu : u = Fin.append p q) (ha : a = Fin.append a' q) (hb : b = Fin.append b' 0) :
    ex (u ⬝ᵥ T *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2) = ex (p ⬝ᵥ rankLeMinpoly T *ᵥ p / 2 + p ⬝ᵥ (b' + zzImpl T *ᵥ q) - a' ⬝ᵥ b' / 2) *
      ex (q ⬝ᵥ T.submatrix (Fin.natAdd g) (Fin.natAdd g) *ᵥ q / 2) := by
  rw [hu, ha, hb, distBound_4 h, appendIdentity_4, appendIdentity_4, ← ThetaGaloisAction.addEqMul, dotProduct_add]
  congr 1
  ring
theorem addIdentity_11 {T : Pt (g + r)} (h : T.IsSymm) (o : Ox r) (c : toLexInProof g M) :
    OptimalSubvarieties.co M T (o, c) = tendstoGtAtTop_2 M (rankLeMinpoly T) c (valueNonpos T o) * ex (oneIdentity_25 T o) := by
  have e : ∀ j, -((o.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then -1 else 0 : ℚ) : ℂ) = comapIffValuation_3 o j := fun j => by
    rcases o with _ | p
    · simp [comapIffValuation_3, inlIdentity]
    · simp only [comapIffValuation_3, inlIdentity, Option.elim]
      split_ifs <;> simp
  rw [tendstoGtAtTop_2, inrInl_20, ← tsum_mul_right]
  refine tsum_congr fun n => term h (funext fun j => ?_) (funext fun j => ?_) (funext fun j => ?_) <;>
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
    simp only [Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right, Sum.elim_inl, Sum.elim_inr, e,
      zero_add, Rat.cast_zero, Pi.zero_apply]
theorem differentiableGtAdd {τ : Pt g} (h : τ ∈ pNeEval g) (c : toLexInProof g M) (z v : Fin g → ℂ) :
    Differentiable ℂ fun s : ℂ => tendstoGtAtTop_2 M τ c (z + s • v) := by
  rw [InrInlCondition.wittVectorIdentity_23]
  exact InrInlCondition.differentiableGtIntermediateField h _ z v
theorem spanBoundIdentity {T : Pt (g + r)} (h : T.IsSymm) (c : toLexInProof g M) : OptimalSubvarieties.co M T (none, c) = spanBound M (rankLeMinpoly T) c := by
  have : comapIffValuation_3 (none : Ox r) = 0 := funext fun _ => Rat.cast_zero
  rw [addIdentity_11 h, oneIdentity_25, atTopElim, valueNonpos, this, mulVec_zero, mulVec_zero, dotProduct_zero, zero_div, ThetaGaloisAction.oneIdentity, mul_one]
  simp only [tendstoGtAtTop_2, inrInl_20, add_zero]
  rfl

def constantCoeffEqAlgebraMap (T Δ : Pt (g + r)) (S : Pt r) (s : ℂ) : Pt (g + r) := T + s • Δ + s ^ 2 • distBound_6 g S
theorem addIdentity_332 (T Δ : Pt (g + r)) (s : ℂ) : constantCoeffEqAlgebraMap T Δ 0 s = T + s • Δ := by simp [constantCoeffEqAlgebraMap, distBound_6]
theorem distBoundIdentity_7 (T : Pt (g + r)) (S : Pt r) : constantCoeffEqAlgebraMap T 0 S 1 = T + distBound_6 g S := by simp [constantCoeffEqAlgebraMap]
theorem tIdentity (T Δ : Pt (g + r)) (S : Pt r) : constantCoeffEqAlgebraMap T Δ S 0 = T := by simp [constantCoeffEqAlgebraMap]
theorem differentiableOnGtBall {T Δ : Pt (g + r)} {S : Pt r} (hT : T ∈ detEqUniv g r) (hΔ : Δ.IsSymm) (h0 : rankLeMinpoly Δ = 0) (hS : S.IsSymm) (s : ℂ) :
    constantCoeffEqAlgebraMap T Δ S s ∈ detEqUniv g r ∧ ∀ o (c : toLexInProof g M), OptimalSubvarieties.co M (constantCoeffEqAlgebraMap T Δ S s) (o, c) =
      tendstoGtAtTop_2 M (rankLeMinpoly T) c (valueNonpos T o + s • valueNonpos Δ o) * ex (oneIdentity_25 T o + s * oneIdentity_25 Δ o + s ^ 2 * atTopElim S o) := by
  have a0 : (constantCoeffEqAlgebraMap T Δ S s).IsSymm := (hT.1.add (hΔ.smul s)).add
    (((IsSymm.fromBlocks isSymm_zero transpose_zero hS).submatrix _).smul _)
  have a1 : rankLeMinpoly (constantCoeffEqAlgebraMap T Δ S s) = rankLeMinpoly T := by
    ext i j
    have : Δ (Fin.castAdd r i) (Fin.castAdd r j) = 0 := congrFun (congrFun h0 i) j
    simp [rankLeMinpoly, constantCoeffEqAlgebraMap, distBound_6, this]
  have a2 : zzImpl (constantCoeffEqAlgebraMap T Δ S s) = zzImpl T + s • zzImpl Δ := by
    ext i j
    simp [zzImpl, constantCoeffEqAlgebraMap, distBound_6]
  have a3 : (constantCoeffEqAlgebraMap T Δ S s).submatrix (Fin.natAdd g) (Fin.natAdd g) = T.submatrix (Fin.natAdd g) (Fin.natAdd g) +
      s • Δ.submatrix (Fin.natAdd g) (Fin.natAdd g) + s ^ 2 • S := by
    ext i j
    simp [constantCoeffEqAlgebraMap, distBound_6]
  refine ⟨⟨a0, (show rankLeMinpoly _ ∈ pNeEval g from a1.symm ▸ hT.2)⟩, fun o c => ?_⟩
  rw [addIdentity_11 a0, a1, valueNonpos, a2, oneIdentity_25, a3]
  simp only [valueNonpos, oneIdentity_25, atTopElim, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, add_div, mul_div_assoc]

theorem isSymmIdentity (a : Ox r → ℂ) (h : a none = 0) : ∃ S : Pt r, S.IsSymm ∧ ∀ o, atTopElim S o = a o := by
  let b : Fin r → Fin r → ℂ := fun i j => a (some ⟨(min i j, max i j), min_le_max⟩)
  have bs : ∀ i j, b j i = b i j := fun i j => congrArg (fun p => a (some p)) (Subtype.ext (Prod.ext (min_comm _ _) (max_comm _ _)))
  refine ⟨Matrix.of fun i j => if i = j then 2 * b i i else b i j - b i i - b j j, Matrix.ext fun i j => ?_, ?_⟩
  · by_cases e : i = j
    · rw [e]; rfl
    · simp only [transpose_apply, of_apply, if_neg e, if_neg (Ne.symm e), bs i j]
      ring
  rintro (_ | ⟨⟨i, j⟩, hij⟩)
  · rw [h, atTopElim, show comapIffValuation_3 (none : Ox r) = 0 from funext fun _ => Rat.cast_zero, zero_dotProduct, zero_div]
  have e0 : a (some ⟨(i, j), hij⟩) = b i j :=
    congrArg (fun p => a (some p)) (Subtype.ext (Prod.ext (min_eq_left hij).symm (max_eq_right hij).symm))
  rw [e0, atTopElim]
  clear_value b
  by_cases e : i = j
  · subst e
    have : comapIffValuation_3 (some ⟨(i, i), hij⟩) = Pi.single i 1 := funext fun l => by
      by_cases h : l = i <;> simp [comapIffValuation_3, inlIdentity, h]
    rw [this]
    simp
  · have : comapIffValuation_3 (some ⟨(i, j), hij⟩) = Pi.single i 1 + Pi.single j 1 := funext fun l => by
      by_cases h : l = i <;> by_cases h' : l = j <;> simp_all [comapIffValuation_3, inlIdentity]
    rw [this]
    simp only [mulVec_add, add_dotProduct, single_dotProduct, mulVec_single_one, Pi.add_apply, col_apply, of_apply, one_mul,
      if_true, if_neg e, if_neg (Ne.symm e), bs i j]
    ring

section line
variable {τ : Pt g} (h : τ ∈ pNeEval g) {c₁ : toLexInProof g M} (z v : Fin g → ℂ)
def MatrixPosDefCondition (M : ℕ) (τ : Pt g) (c : toLexInProof g M) (z v : Fin g → ℂ) : ℂ → ℂ := logDeriv fun s : ℂ => tendstoGtAtTop_2 M τ c (z + s • v)
include h
theorem hasDerivAtGtAdd {s : ℂ} (h0 : tendstoGtAtTop_2 M τ c₁ (z + s • v) ≠ 0) (e : toLexInProof g M) :
    HasDerivAt (fun s : ℂ => tendstoGtAtTop_2 M τ e (z + s • v) / tendstoGtAtTop_2 M τ c₁ (z + s • v)) (derivLogDeriv M τ c₁ (z + s • v) v e) s := by
  unfold derivLogDeriv
  rw [InrInlCondition.wittVectorIdentity_23] at h0 ⊢
  exact InrInlCondition.hasDerivAtGtAdd h v h0 e
theorem valueNeZero_13 (h0 : tendstoGtAtTop_2 M τ c₁ z ≠ 0) : ∀ᶠ s in 𝓝 (0 : ℂ), tendstoGtAtTop_2 M τ c₁ (z + s • v) ≠ 0 :=
  (differentiableGtAdd h _ z v).continuous.continuousAt.eventually_ne (by rwa [zero_smul, add_zero])
theorem analyticAtInProof_67 {s : ℂ} (h0 : tendstoGtAtTop_2 M τ c₁ (z + s • v) ≠ 0) : AnalyticAt ℂ (MatrixPosDefCondition M τ c₁ z v) s :=
  ((differentiableGtAdd h c₁ z v).analyticAt s).deriv.div ((differentiableGtAdd h c₁ z v).analyticAt s) h0
theorem hasDerivAtInProof_2 {s : ℂ} (h0 : tendstoGtAtTop_2 M τ c₁ (z + s • v) ≠ 0) : HasDerivAt (MatrixPosDefCondition M τ c₁ z v) (hasDerivAtGtEval M τ c₁ (z + s • v) v) s := by
  refine (analyticAtInProof_67 h z v h0).differentiableAt.hasDerivAt.congr_deriv (Eq.symm ?_)
  have e : (logDeriv fun t : ℂ => tendstoGtAtTop_2 M τ c₁ (z + s • v + t • v)) = fun t => MatrixPosDefCondition M τ c₁ z v (s + t) := funext fun t => by
    simp only [add_assoc, ← add_smul]
    exact congrArg (· / _) (deriv_comp_const_add (fun s : ℂ => tendstoGtAtTop_2 M τ c₁ (z + s • v)) s t)
  rw [hasDerivAtGtEval, e, deriv_comp_const_add, add_zero]
theorem addEqSub_2 {s : ℂ} (h0 : tendstoGtAtTop_2 M τ c₁ (z + s • v) ≠ 0) {e : toLexInProof g M} (h1 : tendstoGtAtTop_2 M τ e (z + s • v) ≠ 0) :
    (tendstoGtAtTop_2 M τ e (z + s • v) / tendstoGtAtTop_2 M τ c₁ (z + s • v))⁻¹ * derivLogDeriv M τ c₁ (z + s • v) v e = MatrixPosDefCondition M τ e z v s - MatrixPosDefCondition M τ c₁ z v s := by
  rw [← (hasDerivAtGtAdd h z v h0 e).deriv, ← div_eq_inv_mul]
  exact logDeriv_div s h1 h0 (differentiableGtAdd h e z v s) (differentiableGtAdd h c₁ z v s)
theorem hasDerivAtGtPow {s : ℂ} (h0 : tendstoGtAtTop_2 M τ c₁ (z + s • v) ≠ 0) (a b c : ℂ) :
    HasDerivAt (fun s : ℂ => tendstoGtAtTop_2 M τ c₁ (z + s • v) * ex (a + s * b + s ^ 2 * c))
      (tendstoGtAtTop_2 M τ c₁ (z + s • v) * ex (a + s * b + s ^ 2 * c) * (MatrixPosDefCondition M τ c₁ z v s + 2 * Real.pi * I * (b + 2 * s * c))) s := by
  have a1 : HasDerivAt (fun s : ℂ => a + s * b + s ^ 2 * c) (b + 2 * s * c) s :=
    ((((hasDerivAt_id s).mul_const b).const_add a).add ((hasDerivAt_pow 2 s).mul_const c)).congr_deriv (by simp)
  refine ((differentiableGtAdd h c₁ z v s).hasDerivAt.mul (a1.const_mul (2 * Real.pi * I)).cexp).congr_deriv ?_
  rw [MatrixPosDefCondition, logDeriv_apply, ex]
  field_simp
end line

theorem hasDerivAtGtSum_5 {ι : Type} (t : Finset ι) (f : ι → ℂ → ℂ) (e : ι → ℤ) (L : ι → ℂ) {s : ℂ} (h0 : ∀ i, f i s ≠ 0)
    (h : ∀ i, HasDerivAt (f i) (f i s * L i) s) :
    HasDerivAt (fun s => ∏ i ∈ t, f i s ^ e i) ((∏ i ∈ t, f i s ^ e i) * ∑ i ∈ t, e i * L i) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hasDerivAt_const s (1 : ℂ)
  | insert a t ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    refine (((hasDerivAt_zpow (e a) (f a s) (.inl (h0 a))).comp s (h a)).mul ih).congr_deriv ?_
    rw [zpow_sub_one₀ (h0 a), Function.comp_apply]
    have := h0 a
    field_simp

section tr
variable {𝒰 : Ultrafilter ℕ} {F : Subfield (Germ (𝒰 : Filter ℕ) ℂ)}
abbrev germFilter (𝒰 : Ultrafilter ℕ) : (ℕ → ℂ) →+* Germ (𝒰 : Filter ℕ) ℂ := Germ.coeRingHom _
def subringInProof_7 (δ : Derivation F (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)) : Subring (ℂ → ℕ → ℂ) where
  carrier := {φ | ∃ d : ℕ → ℂ, δ (germFilter 𝒰 (φ 0)) = germFilter 𝒰 d ∧ ∀ᶠ m in (𝒰 : Filter ℕ), HasDerivAt (φ · m) (d m) 0}
  mul_mem' := fun {φ ψ} ⟨d, a, b⟩ ⟨d', a', b'⟩ => ⟨d * ψ 0 + φ 0 * d', by
    rw [Pi.mul_apply, map_mul, δ.leibniz, a, a', map_add, map_mul, map_mul, smul_eq_mul, smul_eq_mul]; ring,
    (b.and b').mono fun _ h => h.1.mul h.2⟩
  add_mem' := fun ⟨d, a, b⟩ ⟨d', a', b'⟩ => ⟨d + d', by rw [Pi.add_apply, map_add, map_add, a, a', map_add],
    (b.and b').mono fun _ h => h.1.add h.2⟩
  neg_mem' := fun ⟨d, a, b⟩ => ⟨-d, by rw [Pi.neg_apply, map_neg, map_neg, a, map_neg], b.mono fun _ h => h.neg⟩
  one_mem' := ⟨0, by rw [Pi.one_apply, map_one, δ.map_one_eq_zero, map_zero], .of_forall fun _ => hasDerivAt_const _ _⟩
  zero_mem' := ⟨0, by rw [Pi.zero_apply, map_zero, map_zero], .of_forall fun _ => hasDerivAt_const _ _⟩
variable {δ : Derivation F (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)}
theorem inrEqZero {a : ℕ → ℂ} (h : δ (germFilter 𝒰 a) = 0) : (fun _ => a) ∈ subringInProof_7 δ :=
  ⟨0, h.trans (map_zero _).symm, .of_forall fun _ => hasDerivAt_const _ _⟩
theorem aevalMemSubring_2 {ι : Type} {x : ι → ℂ → ℕ → ℂ} (h : ∀ i, x i ∈ subringInProof_7 δ) (P : MvPolynomial ι ℚ) :
    (fun s m => aeval (fun i => x i s m) P) ∈ subringInProof_7 δ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C]
    exact inrEqZero ((congrArg δ ((germFilter 𝒰).map_rat_algebraMap a)).trans
      (δ.map_algebraMap ⟨algebraMap ℚ _ a, by rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ a⟩))
  | add p q hp hq => simp only [map_add]; exact add_mem hp hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp (h i)
theorem germFilterIdentity {φ : ℂ → ℕ → ℂ} (h : φ ∈ subringInProof_7 δ) {d : ℕ → ℂ} (hd : ∀ᶠ m in (𝒰 : Filter ℕ), HasDerivAt (φ · m) (d m) 0) :
    δ (germFilter 𝒰 (φ 0)) = germFilter 𝒰 d :=
  let ⟨_, a, b⟩ := h
  a.trans (Germ.coe_eq.2 ((b.and hd).mono fun _ h => h.1.unique h.2))
theorem germFilterEqAeval {ι : Type} (x : ι → ℕ → ℂ) (P : MvPolynomial ι ℚ) :
    germFilter 𝒰 (fun m => aeval (fun i => x i m) P) = aeval (fun i => germFilter 𝒰 (x i)) P := by
  rw [← mvPolynomialIdentity_26]
  exact congrArg _ (funext fun m => (mvPolynomialIdentity_26 (Pi.evalRingHom (fun _ => ℂ) m) x P).symm)
end tr

def genIdentity {X : Type} (c₀ : Ox r → toLexInProof g M) (e : X → Ox r → ℤ) (T : Pt (g + r)) : elimAddCases g r M ⊕ X → ℂ :=
  Sum.elim (fun p => OptimalSubvarieties.co M T p / OptimalSubvarieties.co M T (p.1, c₀ p.1)) fun χ => ∏ o, OptimalSubvarieties.co M T (o, c₀ o) ^ e χ o
def PpImpl (𝔲 : Sub r) (e : Ox r → ℤ) : Prop := ∑ o, e o = 0 ∧ ∀ S ∈ 𝔲, ∑ o, (e o : ℚ) * o.elim 0 (idealSpan_2 S) = 0
def SubringContainsSpecialLinear_3 : Prop := ∀ g r M (𝔲 : Sub r) (D : distLeAdd g r M 𝔲) (E : snocLast) V (c₀ : Ox r → toLexInProof g M),
  F.ClosedImpl (detEqUniv g r) (F.mvPolynomialIsHomogeneous_3 D.θ E) V → ∃ (e : Fin D.n → Ox r → ℤ)
    (𝒢 : Set (MvPolynomial (elimAddCases g r M ⊕ Fin D.n) E.toSubfield)), (∀ i, PpImpl 𝔲 (e i)) ∧ ∀ T ∈ V,
    (∀ o, OptimalSubvarieties.co M T (o, c₀ o) ≠ 0) → (∀ f ∈ 𝒢, aeval (genIdentity c₀ e T) f = 0) ∧ ∀ (Δ : Pt (g + r)) (S : Pt r), Δ.IsSymm →
      rankLeMinpoly Δ = 0 → S.IsSymm → MetricBallCondition_4 𝔲 V T → (∀ f ∈ 𝒢, ∀ᶠ s in 𝓝 (0 : ℂ), aeval (genIdentity c₀ e (constantCoeffEqAlgebraMap T Δ S s)) f = 0) →
      ∀ (X : Type) (e' : X → Ox r → ℤ), (∀ χ, PpImpl 𝔲 (e' χ)) → ∀ j, ∀ᶠ s in 𝓝 (0 : ℂ), genIdentity c₀ e' (constantCoeffEqAlgebraMap T Δ S s) j = genIdentity c₀ e' T j
def PolynomialInjOnCondition : Prop := ∀ r (𝔲 : Sub r) (s : Finset (PrimrecConstCondition r)), Function.Bijective (fun (S : 𝔲) (m : s) => idealSpan_2 S.1 m.1) →
  ∃ e : PrimrecConstCondition r → Ox r → ℤ, ∀ μ, PpImpl 𝔲 (e μ) ∧ (μ ∉ s → e μ (some μ) ≠ 0) ∧ ∀ μ' ∉ s, μ' ≠ μ → e μ (some μ') = 0

end OptimalSubvarieties.ThetaGaloisOrbits.AffineHeightSubfieldCondition
