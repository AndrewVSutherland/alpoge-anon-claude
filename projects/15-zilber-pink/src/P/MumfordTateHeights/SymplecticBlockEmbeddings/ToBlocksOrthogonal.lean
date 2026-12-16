import P.MumfordTateHeights.SymplecticBlockEmbeddings.Matrix
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.ThetaGaloisAction
open Matrix Complex
variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}

def idealSpan_2 (K : Type) [Field K] {a b : Type} (X : Matrix a b ℚ) : Matrix a b K := X.map Rat.cast
def aevalEqSpan (K : Type) [Field K] {a b : Type} (U : Submodule ℚ (Matrix a b ℚ)) : Submodule K (Matrix a b K) :=
  Submodule.span K (idealSpan_2 K '' (U : Set (Matrix a b ℚ)))
def matrixInProof_113 {ι ρ R : Type} (Y : Matrix (ι × ρ) Unit R) : Matrix ι ρ R := Matrix.of fun i j => Y (i, j) ()
theorem matrixEqY_4 {ι ρ R : Type} (Y : Matrix (ι × ρ) Unit R) : comapIffValuation_3 (matrixInProof_113 Y) = Y := rfl
theorem subIdentity_323 {ι ρ : Type} (X Y : Matrix ι ρ ℂ) : comapIffValuation_3 (X - Y) = comapIffValuation_3 X - comapIffValuation_3 Y := rfl
theorem charZeroMatrixEq {ι ρ : Type} (c : ℂ) (X : Matrix ι ρ ℂ) : comapIffValuation_3 (c • X) = c • comapIffValuation_3 X := rfl
theorem idealSpanIdentity {K : Type} [Field K] [CharZero K] {a b c : Type} [Fintype b] (X : Matrix a b ℚ) (Y : Matrix b c ℚ) :
    idealSpan_2 K (X * Y) = idealSpan_2 K X * idealSpan_2 K Y := Matrix.map_mul (f := Rat.castHom K)
theorem injectiveIdealSpan {K : Type} [Field K] [CharZero K] {a b : Type} {X Y : Matrix a b ℚ} (h : idealSpan_2 K X = idealSpan_2 K Y) : X = Y := by
  ext i j; exact Rat.cast_injective (congrFun (congrFun h i) j)
theorem idealSpanEqCast {a b : Type} (X : Matrix a b ℤ) : idealSpan_2 ℂ (X.map Int.cast) = idealMvPolynomial X := by ext; simp [idealMvPolynomial, idealSpan_2]
theorem idealSpanGt_4 {a b : Type} [Fintype a] [Fintype b] (X : Matrix a b ℚ) : Bd fun _ => idealSpan_2 ℂ X := by
  obtain ⟨N, hN, m, h⟩ := rangeCastGt fun p : a × b => X p.1 p.2
  exact ⟨N, hN, fun _ => ⟨Matrix.of fun i j => m (i, j), by ext i j; exact (congrFun h (i, j)).symm⟩⟩
theorem Bd.totalDegreeEqAeval {a b : Type} {X : ℕ → Matrix a b ℂ} (h : Bd X) (K : ℕ) : ∃ Y, X K = idealSpan_2 ℂ Y := by
  obtain ⟨D, hD, h⟩ := h
  obtain ⟨Z, e⟩ := h K
  refine ⟨(D : ℚ)⁻¹ • Z.map Int.cast, ?_⟩
  rw [← inv_smul_smul₀ (show (D : ℂ) ≠ 0 by exact_mod_cast hD.ne') (X K), e]; ext; simp [idealSpan_2, idealMvPolynomial]
def aevalEqU (π : Matrix (ι × ρ) (ι × ρ) ℚ) : Submodule ℚ (Matrix ι ρ ℚ) where
  carrier := {x | π * comapIffValuation_3 x = comapIffValuation_3 x}
  zero_mem' := Matrix.mul_zero π
  add_mem' h h' := (Matrix.mul_add π _ _).trans (congrArg₂ (· + ·) h h')
  smul_mem' c _ h := (Matrix.mul_smul π c _).trans (congrArg (c • ·) h)
def comapIffValuation_2 {ι ρ R : Type} (π : Matrix (ι × ρ) (ι × ρ) R) (q : ι × ρ) : Matrix ι ρ R := Matrix.of fun i j => π (i, j) q
omit [DecidableEq ι] [DecidableEq ρ] in
theorem coeffMemF {π : Matrix (ι × ρ) (ι × ρ) ℚ} (h : π * π = π) (q : ι × ρ) : comapIffValuation_2 π q ∈ aevalEqU π := by
  ext p k; exact congrFun (congrFun h p) q
omit [DecidableEq ι] [DecidableEq ρ] in
theorem submoduleIffMvPolynomial {K : Type} [Field K] [CharZero K] {π : Matrix (ι × ρ) (ι × ρ) ℚ} (h : π * π = π) {X : Matrix ι ρ K} :
    X ∈ aevalEqSpan K (aevalEqU π) ↔ idealSpan_2 K π * comapIffValuation_3 X = comapIffValuation_3 X := by
  refine ⟨fun hX => ?_, fun e => ?_⟩
  · induction hX using Submodule.span_induction with
    | mem x hx => obtain ⟨y, hy, rfl⟩ := hx; exact (idealSpanIdentity π (comapIffValuation_3 y)).symm.trans (congrArg (idealSpan_2 K) hy)
    | zero => exact Matrix.mul_zero _
    | add x y _ _ a b => exact (Matrix.mul_add _ _ _).trans (congrArg₂ (· + ·) a b)
    | smul c x _ a => exact (Matrix.mul_smul _ c _).trans (congrArg (c • ·) a)
  · have : X = ∑ q : ι × ρ, X q.1 q.2 • idealSpan_2 K (comapIffValuation_2 π q) := by
      ext i j; simpa [Matrix.sum_apply, mul_apply, idealSpan_2, comapIffValuation_2, comapIffValuation_3, mul_comm] using (congrFun (congrFun e (i, j)) ()).symm
    rw [this]
    exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, coeffMemF h q, rfl⟩)
def matrixInProof_91 (ι ρ : Type) : (ι × ρ → ℚ) ≃ₗ[ℚ] Matrix ι ρ ℚ where
  toFun y := Matrix.of fun i j => y (i, j)
  invFun X p := X p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
theorem finrankEqTrace {π : Matrix (ι × ρ) (ι × ρ) ℚ} (h : π * π = π) : (Module.finrank ℚ (aevalEqU π) : ℚ) = π.trace := by
  have : LinearMap.IsProj (aevalEqU π) ((matrixInProof_91 ι ρ).conj (toLin' π)) :=
    ⟨fun x => show π * (π * comapIffValuation_3 x) = π * comapIffValuation_3 x by rw [← Matrix.mul_assoc, h], fun x hx => congrArg matrixInProof_113 hx⟩
  rw [← this.trace, LinearMap.trace_conj', trace_toLin'_eq]
theorem matrixEqZero_66 (B : Submodule ℚ (Matrix ι ρ ℚ)) {O : Matrix ι ι ℚ} {ε : ℚ} (hO : Oᵀ = ε • O)
    (nd : ∀ x ∈ B, (∀ y ∈ B, (xᵀ * (O * y)).trace = 0) → x = 0) :
    ∃ π : Matrix (ι × ρ) (ι × ρ) ℚ, π * π = π ∧ πᵀ * valuationLePow ρ O = valuationLePow ρ O * π ∧ B = aevalEqU π := by
  let β : LinearMap.BilinForm ℚ (Matrix ι ρ ℚ) := LinearMap.mk₂ ℚ (fun x y => (xᵀ * (O * y)).trace)
    (by simp [Matrix.add_mul]) (by simp) (by simp [Matrix.mul_add]) (by simp)
  have ratFuncEqTop : β.IsRefl := fun x y h => by
    change (yᵀ * (O * x)).trace = 0
    rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, hO, Matrix.mul_assoc, Matrix.smul_mul,
      Matrix.mul_smul, trace_smul, show (xᵀ * (O * y)).trace = 0 from h, smul_zero]
  have c : IsCompl B (β.orthogonal B) := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint ratFuncEqTop).2
    (Submodule.disjoint_def.2 fun x a b => nd x a fun y hy => ratFuncEqTop _ _ (b y hy))
  obtain ⟨f, f1, f2⟩ : ∃ f : Matrix ι ρ ℚ →ₗ[ℚ] Matrix ι ρ ℚ, (∀ x ∈ B, f x = x) ∧ ∀ x ∈ β.orthogonal B, f x = 0 :=
    ⟨LinearMap.ofIsCompl c B.subtype 0, fun x h => LinearMap.ofIsCompl_apply_left c ⟨x, h⟩,
      fun x h => LinearMap.ofIsCompl_apply_right c ⟨x, h⟩⟩
  have f3Impl : ∀ x, f x ∈ B ∧ x - f x ∈ β.orthogonal B := fun x => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (c.sup_eq_top ▸ Submodule.mem_top (x := x))
    rw [map_add, f1 a ha, f2 b hb, add_zero, add_sub_cancel_left]; exact ⟨ha, hb⟩
  obtain ⟨π, hπ⟩ : ∃ π : Matrix (ι × ρ) (ι × ρ) ℚ, ∀ x, π * comapIffValuation_3 x = comapIffValuation_3 (f x) :=
    ⟨LinearMap.toMatrix' ((matrixInProof_91 ι ρ).symm.conj f), fun x => by
      ext p k; exact congrFun (LinearMap.toMatrix'_mulVec ((matrixInProof_91 ι ρ).symm.conj f) ((matrixInProof_91 ι ρ).symm x)) p⟩
  have ext : ∀ X Y : Matrix (ι × ρ) (ι × ρ) ℚ, (∀ x y : Matrix ι ρ ℚ, (comapIffValuation_3 x)ᵀ * (X * comapIffValuation_3 y) = (comapIffValuation_3 x)ᵀ * (Y * comapIffValuation_3 y)) →
      X = Y := fun X Y h => by
    ext p q; simpa [mul_apply, comapIffValuation_3, comapIffValuation_2, one_apply] using congrFun (congrFun (h (comapIffValuation_2 1 p) (comapIffValuation_2 1 q)) ()) ()
  refine ⟨π, ext _ _ fun x y => by rw [Matrix.mul_assoc, hπ, hπ, f1 _ (f3Impl y).1], ext _ _ fun x y => ?_,
    Submodule.ext fun x => ⟨fun h => (hπ x).trans (by rw [f1 x h]), fun h => ?_⟩⟩
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ πᵀ, ← transpose_mul, hπ, hπ, mulIdentity_131, mulIdentity_131, traceIdentity_9, traceIdentity_9]
    have a : β _ _ = 0 := (f3Impl y).2 _ (f3Impl x).1
    have b : β _ _ = 0 := ratFuncEqTop _ _ ((f3Impl x).2 _ (f3Impl y).1)
    simp only [map_sub, LinearMap.sub_apply, sub_eq_zero] at a b
    ext; exact a.trans b.symm
  · rw [show x = f x from congrArg matrixInProof_113 (h.symm.trans (hπ x))]; exact (f3Impl x).1
theorem subringInProof_363 {a : Type} [Fintype a] {X : ℕ → Matrix a Unit ℂ}
    (h : ∀ q, subringInProof_5 fun K => (Matrix.of fun _ _ => X K q () : Matrix Unit Unit ℂ)) : subringInProof_5 X := fun N hN => by
  choose K₀ h0 h using fun q => h q N hN
  refine ⟨∏ q, K₀ q, Finset.prod_pos fun q _ => h0 q, fun K a b => ?_⟩
  choose Z e using fun q => h q K a ((Finset.dvd_prod_of_mem _ (Finset.mem_univ q)).trans b)
  exact ⟨Matrix.of fun q _ => Z q () (), by ext q k; exact congrFun (congrFun (e q) ()) ()⟩
omit [DecidableEq ι] [DecidableEq ρ] in
theorem traceIdentity_50 {O : Matrix ι ι ℂ} (hO : Oᵀ = -O) {μ : Matrix ρ ρ ℂ} (hμ : μ.IsSymm) (x y : Matrix ι ρ ℂ) :
    ((yᵀ * O * x - xᵀ * O * y) * μ).trace = -2 * (xᵀ * (O * (y * μ))).trace := by
  rw [Matrix.sub_mul, trace_sub, ← trace_transpose (yᵀ * O * x * μ), transpose_mul, hμ.eq, trace_mul_comm]
  simp [hO, Matrix.mul_assoc]; ring
def E3 (Ω : Matrix ι ι ℤ) (c : ℂ) (a : Matrix ι ι ℂ) (v : Matrix ι ρ ℂ) (S : Matrix ρ ρ ℂ) : M3Impl ι ρ ℂ :=
  fromBlocks a (fromCols 0 v) (fromRows (-(vᵀ * matrixInProof_8 Ω)) 0) (fromBlocks (-c • 1) S 0 (c • 1))
theorem mulMemOfReal {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ carrierInProof : (ι → ℂ) → ℂ} (D : BaseRedAlgebraMapOnFunData Ω χ J Θ) (D' : BaseRedAlgebraMapOnFunData Ω χ' J' carrierInProof)
    (F : MatrixInjAddSubgroupFromBlocksData Ω Θ) (F' : MatrixInjAddSubgroupFromBlocksData Ω carrierInProof) {v v' : Matrix ι ρ ℝ} {s s' : Matrix ρ ρ ℂ} {U : ℕ → M3Impl ι ρ ℤ}
    (M : subalgebraInProof_6 Ω σ Θ carrierInProof (v.map ofReal) (v'.map ofReal) s s' U) (ssImpl : s.IsSymm) (xIdentity_34 : s'.IsSymm) (pos : (-(matrixInProof_6 Ω * J)).PosDef)
    {B : Submodule ℚ (Matrix ι ρ ℚ)} {L : Submodule ℚ (Matrix ρ ρ ℚ)} {O : Matrix ι ι ℚ} (hO : O = Ω.map Int.cast)
    (hL : ∀ S ∈ L, S.IsSymm) (hB : ∀ x ∈ B, ∀ y ∈ B, yᵀ * O * x - xᵀ * O * y ∈ L) (hJImpl : ∀ b ∈ B, J * idealSpan_2 ℝ b ∈ aevalEqSpan ℝ B)
    (hvImpl : v ∈ aevalEqSpan ℝ B) (hs : s ∈ aevalEqSpan ℂ L) : ∃ (b₀ : Matrix ι ρ ℚ) (c₀ : Matrix ρ ρ ℚ) (B' : Submodule ℚ (Matrix ι ρ ℚ))
      (𝒯 : Set (Matrix ι ι ℚ)) (b : ℕ → Matrix ι ρ ℚ) (c : ℕ → Matrix ρ ρ ℚ) (d : ℕ → M3Impl ι ρ ℤ), c₀.IsSymm ∧
      Module.finrank ℚ B' = Module.finrank ℚ B ∧ (∀ X ∈ 𝒯, J' * idealSpan_2 ℝ X = idealSpan_2 ℝ X * J') ∧
      (∀ a, (∀ X ∈ 𝒯, a * X = X * a) → ∀ x ∈ B', a * x ∈ B') ∧ (∀ x ∈ B', ∀ y ∈ B', yᵀ * O * x - xᵀ * O * y ∈ L) ∧
      v' + idealSpan_2 ℝ b₀ ∈ aevalEqSpan ℝ B' ∧ s' + (idealSpan_2 ℂ c₀ + (2 : ℂ)⁻¹ • ((v'.map ofReal)ᵀ * matrixInProof_8 Ω * idealSpan_2 ℂ b₀ -
        (idealSpan_2 ℂ b₀)ᵀ * matrixInProof_8 Ω * v'.map ofReal)) ∈ aevalEqSpan ℂ L ∧ (∀ K, b K ∈ B' ∧ c K ∈ L) ∧ (Bd fun K => idealSpan_2 ℂ (b K)) ∧
      (Bd fun K => idealSpan_2 ℂ (c K)) ∧
      (subringInProof_5 fun K => MvPolynomialIdealCondition Ω 1 (idealSpan_2 ℂ b₀) (idealSpan_2 ℂ c₀) * matrixInProof_8 (U K) - MvPolynomialIdealCondition Ω 1 (idealSpan_2 ℂ (b K)) (idealSpan_2 ℂ (c K)) * matrixInProof_8 (d K)) ∧
      ∀ x ∈ B, ∃ (x' : ℕ → Matrix ι ρ ℚ) (k : ℕ → ℤ), (∀ K, x' K ∈ B') ∧ (Bd fun K => idealSpan_2 ℂ (x' K)) ∧
        ∀ (t : ℂ) a (a' : ℕ → Matrix ι ι ℂ) S, (subringInProof_5 fun K => matrixInProof_8 (U K).toBlocks₁₁ * a - a' K * matrixInProof_8 (U K).toBlocks₁₁) →
          subringInProof_5 fun K => matrixInProof_8 (d K) * E3 Ω t a (idealSpan_2 ℂ x) S - E3 Ω t (a' K) (idealSpan_2 ℂ (x' K)) ((k K : ℂ) • S) * matrixInProof_8 (d K) := by
  have valuationSubringMembership_2 : idealSpan_2 ℂ O = matrixInProof_8 Ω := hO ▸ idealSpanEqCast Ω
  have hSubMemIdentity_2 : idealSpan_2 ℝ O = matrixInProof_6 Ω := by rw [hO]; ext; simp [idealSpan_2, matrixIdentity_214]
  have overSpec_2 : (matrixInProof_8 Ω)ᵀ = -matrixInProof_8 Ω := by rw [← matrixIdentity_75, D.form.equivPerm_3, map_neg]
  have subringInProof_32 : valuationLePow ρ (matrixInProof_8 Ω) * valuationLePow ρ (matrixInProof_8 Ω) = -1 := by rw [cardInProof_3, ← map_mul, D.form.sq, map_neg, map_one, matrixIdentity_613]
  have can : ∀ X Y : Matrix (ι × ρ) (ι × ρ) ℂ, valuationLePow ρ (matrixInProof_8 Ω) * X = valuationLePow ρ (matrixInProof_8 Ω) * Y → X = Y := fun X Y h => by
    simpa [← mul_assoc, subringInProof_32] using congrArg (valuationLePow ρ (matrixInProof_8 Ω) * ·) h
  have submoduleArgProdGt : ∀ {π : Matrix (ι × ρ) (ι × ρ) ℚ} {X : Matrix ι ρ ℝ}, idealSpan_2 ℝ π * comapIffValuation_3 X = comapIffValuation_3 X ↔
      idealSpan_2 ℂ π * comapIffValuation_3 (X.map ofReal) = comapIffValuation_3 (X.map ofReal) := by
    simp [← Matrix.ext_iff, mul_apply, idealSpan_2, comapIffValuation_3, ← ofReal_inj]
  have matrixInProof_17 : ∀ {a : Type} [Fintype a] {π : Matrix (a × ρ) (a × ρ) ℚ} {x : Matrix a ρ ℚ}, x ∈ aevalEqU π ↔
      idealSpan_2 ℂ π * comapIffValuation_3 (idealSpan_2 ℂ x) = comapIffValuation_3 (idealSpan_2 ℂ x) := fun {_ _ π x} =>
    ⟨fun h => (idealSpanIdentity π (comapIffValuation_3 x)).symm.trans (congrArg (idealSpan_2 ℂ) h), fun h => injectiveIdealSpan ((idealSpanIdentity π (comapIffValuation_3 x)).trans h)⟩
  have rNeEval : ∀ x y : Matrix ι ρ ℚ, idealSpan_2 ℂ (yᵀ * O * x - xᵀ * O * y) =
      (idealSpan_2 ℂ y)ᵀ * matrixInProof_8 Ω * idealSpan_2 ℂ x - (idealSpan_2 ℂ x)ᵀ * matrixInProof_8 Ω * idealSpan_2 ℂ y := fun x y => by rw [← valuationSubringMembership_2]; ext; simp [idealSpan_2, mul_apply]
  obtain ⟨π, p1, p2, rfl⟩ := matrixEqZero_66 B (O := O) (ε := -1) (by rw [hO, ← transpose_map, D.form.equivPerm_3]; ext; simp)
    fun x hx h => by
      have h1 : ∀ Y ∈ aevalEqSpan ℝ B, ((idealSpan_2 ℝ x)ᵀ * (matrixInProof_6 Ω * Y)).trace = 0 := fun Y hY => by
        induction hY using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨y, hy, rfl⟩ := hy
          simpa [← hSubMemIdentity_2, trace, mul_apply, idealSpan_2] using congrArg (Rat.cast : ℚ → ℝ) (h y hy)
        | zero => simp
        | add x y _ _ a b => simp [Matrix.mul_add, a, b]
        | smul c x _ a => simp [a]
      have h2 := (pos.posSemidef.conjTranspose_mul_mul_same (idealSpan_2 ℝ x)).trace_eq_zero_iff.1 (by
        simpa [Matrix.mul_assoc] using h1 _ (hJImpl x hx))
      ext i j
      by_contra h0
      refine (pos.dotProduct_mulVec_pos (x := (idealSpan_2 ℝ x).col j) fun e => h0 (by simpa [idealSpan_2] using congrFun e i)).ne' ?_
      rw [Matrix.mul_assoc] at h2; exact congrFun (congrFun h2 j) j
  obtain ⟨p, q1Impl, -, rfl⟩ := matrixEqZero_66 L (O := 1) (ε := 1) (by simp) fun x hx h =>
    trace_conjTranspose_mul_self_eq_zero_iff.1 (by simpa using h x hx)
  have b1Impl : ∀ {a : Type} [Fintype a] [DecidableEq a], Bd fun _ : ℕ => (1 : Matrix a a ℂ) := by
    intro a _ _; simpa using matrixGt_17 fun _ => (1 : Matrix a a ℤ)
  obtain ⟨n, hn, hZImpl⟩ := b1Impl.intermediateFieldGt (idealSpanGt_4 p)
  obtain ⟨Z, hZImpl⟩ := hZImpl 0
  let μ : ρ × ρ → Matrix ρ ρ ℤ := fun q => comapIffValuation_2 Zᵀ q + (comapIffValuation_2 Zᵀ q)ᵀ
  have μs : ∀ q, (μ q).IsSymm := fun q => isSymm_add_transpose_self _
  have μ1 : ∀ q (X : Matrix ρ ρ ℂ), (X * idealMvPolynomial (μ q)).trace = n * ((1 - idealSpan_2 ℂ p) * comapIffValuation_3 (X + Xᵀ) : Matrix _ Unit ℂ) q () :=
    fun q X => by
      rw [← smul_eq_mul (n : ℂ), ← Matrix.smul_apply, ← Matrix.smul_mul, show (n : ℂ) • (1 - idealSpan_2 ℂ p) = idealMvPolynomial Z from hZImpl]
      simp only [μ, comapIffValuation_2, idealMvPolynomial, comapIffValuation_3, trace, diag_apply, mul_apply, map_apply, of_apply, Matrix.add_apply, transpose_apply,
        Fintype.sum_prod_type, Int.cast_add, mul_add, add_mul, Finset.sum_add_distrib, mul_comm (X _ _)]
      rw [add_comm, Finset.sum_comm (f := fun i j => (Z q (i, j) : ℂ) * X j i)]
  have n0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have μ2 : ∀ {X : Matrix ρ ρ ℂ}, X.IsSymm → ((∀ q, (X * idealMvPolynomial (μ q)).trace = 0) ↔ idealSpan_2 ℂ p * comapIffValuation_3 X = comapIffValuation_3 X) := fun {X} h => by
    simp only [μ1, h.eq, mul_eq_zero_iff_left n0, show comapIffValuation_3 (X + X) = comapIffValuation_3 X + comapIffValuation_3 X from rfl, Matrix.mul_add, Matrix.add_apply,
      add_self_eq_zero, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, sub_eq_zero]
    exact ⟨fun h => by ext q k; exact (h q).symm, fun h q => by rw [h]⟩
  have constantCoeffEqAdd : ∀ x y : Matrix ι ρ ℂ, (yᵀ * matrixInProof_8 Ω * x - xᵀ * matrixInProof_8 Ω * y).IsSymm := fun x y => by
    simp [IsSymm, overSpec_2, Matrix.mul_assoc, sub_eq_add_neg, add_comm]
  have inrGt : ∀ (x y : Matrix ι ρ ℂ) (ν : Matrix ρ ρ ℂ), (xᵀ * (matrixInProof_8 Ω * (y * ν))).trace =
      ((comapIffValuation_3 x)ᵀ * (valuationLePow ρ (matrixInProof_8 Ω) * (matrixInProof_72 ι ν * comapIffValuation_3 y)) : Matrix Unit Unit ℂ) () () := fun x y ν => by
    rw [← mulEqMatrix_5, mulIdentity_131, traceIdentity_9]; rfl
  have BinaryPolynomialImpl : (idealSpan_2 ℂ π)ᵀ * valuationLePow ρ (matrixInProof_8 Ω) = valuationLePow ρ (matrixInProof_8 Ω) * idealSpan_2 ℂ π := by
    have := congrArg (idealSpan_2 ℂ) p2
    rwa [idealSpanIdentity, idealSpanIdentity, show idealSpan_2 ℂ (valuationLePow ρ O) = valuationLePow ρ (idealSpan_2 ℂ O) from coeffIdentityMapZero (Rat.castHom ℂ) O, valuationSubringMembership_2] at this
  obtain ⟨κ, V⟩ := M.am.val
  obtain ⟨v₁, h₁, l₁⟩ := M.valGt D' V
  obtain ⟨π', b₀, matrixInProof_966, bbImpl, r1, r2, addBound, e, zMod_4, hb, ε, H⟩ := existsMatrixMatrix_3 D D' ⟨⟨_, _, D⟩, ⟨_, _, D'⟩, h₁, v₁, F, F'⟩ l₁
    (fun _ _ => ofReal_im _) (fun _ _ => ofReal_im _) (idealSpanGt_4 π) (by rw [← idealSpanIdentity, p1]) BinaryPolynomialImpl (by
      have a : idealSpan_2 ℂ π * (valuationLePow ρ (matrixInProof_12 J) * idealSpan_2 ℂ π) = valuationLePow ρ (matrixInProof_12 J) * idealSpan_2 ℂ π := by
        ext x y
        have := submoduleArgProdGt.1 ((submoduleIffMvPolynomial p1).1 (hJImpl _ (coeffMemF p1 y)))
        rw [show (J * idealSpan_2 ℝ (comapIffValuation_2 π y)).map ofReal = matrixInProof_12 J * comapIffValuation_2 (idealSpan_2 ℂ π) y by ext; simp [mul_apply, idealSpan_2, comapIffValuation_2, matrixIdentity_199],
          ← mulIdentity_131] at this
        exact congrFun (congrFun this x) ()
      have b : (valuationLePow ρ (matrixInProof_12 J))ᵀ * valuationLePow ρ (matrixInProof_8 Ω) = -(valuationLePow ρ (matrixInProof_8 Ω) * valuationLePow ρ (matrixInProof_12 J)) := by
        simpa only [map_add, map_mul, matrixIdentity_500, matrixIdentity_55, matrixIdentity_463, matrixIdentity_449, map_zero, add_eq_zero_iff_eq_neg] using
          congrArg matrixInProof_12 (D.pow (ρ := ρ)).sp
      have c := congrArg (fun X => Xᵀ * valuationLePow ρ (matrixInProof_8 Ω)) a
      simp only [transpose_mul, mul_assoc, BinaryPolynomialImpl, b] at c
      rw [← mul_assoc _ (valuationLePow ρ (matrixInProof_8 Ω)), b, neg_mul, mul_neg, mul_neg, neg_inj, mul_assoc, ← mul_assoc, ← mul_assoc _ (valuationLePow _ _),
        BinaryPolynomialImpl, mul_assoc, mul_assoc, a, ← mul_assoc (idealSpan_2 ℂ π)ᵀ, BinaryPolynomialImpl, mul_assoc _ (idealSpan_2 ℂ π)] at c
      exact (can _ _ c).symm) (submoduleArgProdGt.1 ((submoduleIffMvPolynomial p1).1 hvImpl))
  replace H := fun q => H (μ q) (μs q) (can _ _ (by
      rw [← mul_assoc, ← mul_assoc, ← BinaryPolynomialImpl, mul_assoc, mul_assoc, mul_zero]
      ext x y
      have := (μ2 (constantCoeffEqAdd _ _)).2 (rNeEval _ _ ▸ matrixInProof_17.1 (hB _ (coeffMemF p1 x) _ (coeffMemF p1 y))) q
      rw [traceIdentity_50 overSpec_2 (μ := idealMvPolynomial (μ q)) ((μs q).map _), mul_eq_zero_iff_left (by norm_num), inrGt] at this
      exact this)) ((μ2 ssImpl).2 ((submoduleIffMvPolynomial q1Impl).1 hs) q)
  obtain ⟨π', rfl⟩ := matrixInProof_966.totalDegreeEqAeval 0
  obtain ⟨b₀, hb₀⟩ := bbImpl.existsCharZeroIsAlgClosed.totalDegreeEqAeval 0
  obtain rfl := neg_eq_iff_eq_neg.1 hb₀
  have hOfRealEqDet : π' * π' = π' := injectiveIdealSpan ((idealSpanIdentity _ _).trans r1)
  have hIdealSpanIdentity : idealSpan_2 ℂ p * idealSpan_2 ℂ p = idealSpan_2 ℂ p := by rw [← idealSpanIdentity, q1Impl]
  choose! k hk using fun K (hK : 0 < K) => existsNeZeroNe σ hK
  obtain ⟨n₁, e₄, f₁⟩ := M.smImpl D.form hk
  have subInProof_39 := matrixGt_17 fun _ => Ω
  have bu := matrixGt_17 fun K => (U K).toBlocks₁₁
  have mvPolynomialBound_3 := onePosAddIdentityGt fun K => matrixInProof_154 (U K)
  have boundedDegreeMvPolynomial_6 := onePosAddIdentityGt fun K => matrixInProof_157 (U K)
  have b0Impl := idealSpanGt_4 b₀
  have hMatrix_13 : ∀ {a : Type} {X : ℕ → Matrix a ρ ℂ}, Bd X → Bd fun K => comapIffValuation_3 (X K) := fun h =>
    h.smImpl (fun (p : _ × ρ) (_ : Unit) => p.1) fun p _ => p.2
  have hMatrixIdentity_130 : ∀ {a : Type} {X : ℕ → Matrix (a × ρ) Unit ℂ}, Bd X → Bd fun K => matrixInProof_113 (X K) := fun h =>
    h.smImpl (fun i j => (i, j)) fun _ _ => ()
  have hSubringIdentity_56 : ∀ {a : Type} {X : ℕ → Matrix a ρ ℂ}, (subringInProof_5 fun K => comapIffValuation_3 (X K)) → subringInProof_5 X := fun h =>
    h.smImpl (fun i j => (i, j)) fun _ _ => ()
  have hTwoPosIdentity_3 := ((boundedDegreeMvPolynomial_6.add boundedDegreeMvPolynomial_6.T).add (((mvPolynomialBound_3.T.mul subInProof_39).mul b0Impl).intermediateFieldGt ((b0Impl.T.mul subInProof_39).mul mvPolynomialBound_3))).evalLePow two_pos
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, s₁ = s' + (2 : ℂ)⁻¹ • ((v'.map ofReal)ᵀ * matrixInProof_8 Ω * idealSpan_2 ℂ b₀ - (idealSpan_2 ℂ b₀)ᵀ * matrixInProof_8 Ω * v'.map ofReal) :=
    ⟨_, rfl⟩
  have hEvalIdentity_16 : subringInProof_5 fun K => (1 - idealSpan_2 ℂ p) * comapIffValuation_3 s₁ - (1 - idealSpan_2 ℂ p) * comapIffValuation_3 (((2 : ℕ) : ℂ)⁻¹ • (idealMvPolynomial (matrixInProof_157 (U K)) + (idealMvPolynomial (matrixInProof_157 (U K)))ᵀ +
      ((idealMvPolynomial (matrixInProof_154 (U K)))ᵀ * matrixInProof_8 Ω * idealSpan_2 ℂ b₀ - (idealSpan_2 ℂ b₀)ᵀ * matrixInProof_8 Ω * idealMvPolynomial (matrixInProof_154 (U K))))) :=
    subringInProof_363 fun q => (((H q).2.evalLePow hn).evalLePow two_pos).congr fun K _ => by
      ext
      simp only [trdegEqAdd, of_apply, Matrix.smul_apply, μ1, smul_eq_mul, inv_mul_cancel_left₀ n0]
      rw [← smul_eq_mul, ← Matrix.smul_apply, ← Matrix.mul_smul, ← Matrix.mul_sub, ← subIdentity_323, ← charZeroMatrixEq]
      refine congrArg (fun X => ((1 - idealSpan_2 ℂ p) * comapIffValuation_3 X : Matrix _ Unit ℂ) q ()) ?_
      simp only [hs₁, transpose_add, transpose_sub, transpose_mul, transpose_neg, transpose_transpose, overSpec_2, xIdentity_34.eq,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, Nat.cast_ofNat]
      module
  obtain ⟨c₀, hc₀⟩ := (hMatrixIdentity_130 (aGt_2 hEvalIdentity_16 ((b1Impl.intermediateFieldGt (idealSpanGt_4 p)).mul (hMatrix_13 hTwoPosIdentity_3))).existsCharZeroIsAlgClosed).totalDegreeEqAeval 0
  replace hc₀ : comapIffValuation_3 (idealSpan_2 ℂ c₀) = -((1 - idealSpan_2 ℂ p) * comapIffValuation_3 s₁) := (congrArg comapIffValuation_3 hc₀).symm
  have m1 : s₁ + idealSpan_2 ℂ c₀ ∈ aevalEqSpan ℂ (aevalEqU p) := (submoduleIffMvPolynomial q1Impl).2 (by
    rw [show comapIffValuation_3 (s₁ + idealSpan_2 ℂ c₀) = comapIffValuation_3 s₁ + comapIffValuation_3 (idealSpan_2 ℂ c₀) from rfl, hc₀]
    simp [Matrix.sub_mul, ← Matrix.mul_assoc, hIdealSpanIdentity])
  have hAddEqMatrixIdentity := hMatrixIdentity_130 (matrixInProof_966.mul (hMatrix_13 mvPolynomialBound_3))
  have hToBlocks := hMatrixIdentity_130 ((idealSpanGt_4 p).mul (hMatrix_13 hTwoPosIdentity_3))
  choose b hb' using hAddEqMatrixIdentity.totalDegreeEqAeval
  choose c hc' using hToBlocks.totalDegreeEqAeval
  have ε' : subringInProof_5 fun K => idealMvPolynomial (matrixInProof_154 (U K)) + idealSpan_2 ℂ b₀ - idealSpan_2 ℂ (b K) := hSubringIdentity_56 (ε.existsCharZeroIsAlgClosed.congr fun K _ => by
    rw [← hb']; ext; simp [comapIffValuation_3, matrixInProof_113, Matrix.sub_mul]; ring)
  have hMatrixIdentity_223 := hSubringIdentity_56 (X := fun K => ((2 : ℕ) : ℂ)⁻¹ • (idealMvPolynomial (matrixInProof_157 (U K)) + (idealMvPolynomial (matrixInProof_157 (U K)))ᵀ +
      ((idealMvPolynomial (matrixInProof_154 (U K)))ᵀ * matrixInProof_8 Ω * idealSpan_2 ℂ b₀ - (idealSpan_2 ℂ b₀)ᵀ * matrixInProof_8 Ω * idealMvPolynomial (matrixInProof_154 (U K)))) + idealSpan_2 ℂ c₀ - idealSpan_2 ℂ (c K)) (hEvalIdentity_16.existsCharZeroIsAlgClosed.congr fun K _ => by
    rw [← hc', neg_sub, sub_eq_add_neg _ (_ * comapIffValuation_3 s₁), ← hc₀, Matrix.sub_mul, Matrix.one_mul, sub_add_eq_add_sub]; rfl)
  have minpolyIdentity : ∀ K, matrixInProof_8 (MatrixDetCondition (U K).toBlocks₁₁ (0 : Matrix ι ρ ℤ) 0 (k K) 0) = MatrixDetCondition (matrixInProof_8 (U K).toBlocks₁₁) 0 0 (k K : ℂ) 0 :=
    fun K => by ext (i | i | i) (j | j | j) <;> simp [MatrixDetCondition, matrixIdentity_70, one_apply, -zsmul_eq_mul, smul_one_eq_diagonal, diagonal_apply]
  have s0 : ∀ {a : Type} (X : ℕ → Matrix a a ℂ), subringInProof_5 fun K => X K - X K := fun X N _ =>
    ⟨1, one_pos, fun K _ _ => ⟨0, by ext; simp [idealMvPolynomial]⟩⟩
  simp only [hb', hc'] at hAddEqMatrixIdentity hToBlocks
  refine ⟨b₀, c₀, aevalEqU π', Set.range fun j : ρ × ρ => Matrix.of fun i i' => π' (i, j.1) (i', j.2), b, c,
    fun K => MatrixDetCondition (U K).toBlocks₁₁ 0 0 (k K) 0, injectiveIdealSpan (K := ℂ) ?_, ?_, ?_, fun a h x hx => ?_, fun x hx y hy => ?_,
    (submoduleIffMvPolynomial hOfRealEqDet).2 (submoduleArgProdGt.2 ?_), by rwa [hs₁, add_assoc, add_comm (_ • _)] at m1,
    fun K => ⟨matrixInProof_17.2 (by rw [← hb', matrixEqY_4, ← Matrix.mul_assoc, r1]), matrixInProof_17.2 (by rw [← hc', matrixEqY_4, ← Matrix.mul_assoc, hIdealSpanIdentity])⟩,
    hAddEqMatrixIdentity, hToBlocks, (((matrixGtTwoPosGt b1Impl b0Impl (idealSpanGt_4 c₀)).mulMemToSubmodule_2 n₁).add (subringGtSub_2 (k := fun K => k K) (s0 _) (ε'.congr fun K _ => ?_)
      (((ε'.T.mul subInProof_39).mul bu).existsCharZeroIsAlgClosed.congr fun K _ => ?_) ((hMatrixIdentity_223.add (((f₁.intermediateFieldGt ((ε'.T.mul subInProof_39).mul (mvPolynomialBound_3.add b0Impl))).intermediateFieldGt
        ((hAddEqMatrixIdentity.T.mul subInProof_39).mulMemToSubmodule_2 ε')).evalLePow two_pos)).congr fun K _ => ?_))).congr fun K _ => by
      rw [mul_sub, minpolyIdentity, MvPolynomialIdealCondition, MvPolynomialIdealCondition, mulEqAdd_57, mulEqAdd_57, one_mul (k K : ℂ), sub_add_sub_cancel], fun x hx => ?_⟩
  · have : ∀ X ∈ aevalEqSpan ℂ (aevalEqU p), X.IsSymm := fun X hX => by
      induction hX using Submodule.span_induction with
      | mem y hy => obtain ⟨y, hy, rfl⟩ := hy; exact (hL y hy).map _
      | zero => exact isSymm_zero
      | add x y _ _ a b => exact a.add b
      | smul c x _ a => exact a.smul c
    have := (this _ m1).sub (hs₁ ▸ xIdentity_34.add ((constantCoeffEqAdd _ _).smul _) : s₁.IsSymm)
    rwa [add_sub_cancel_left] at this
  · refine Nat.cast_injective (R := ℚ) ?_
    rw [finrankEqTrace hOfRealEqDet, finrankEqTrace p1]
    exact Rat.cast_injective (α := ℂ) (by simpa [trace, idealSpan_2] using zMod_4)
  · rintro _ ⟨j, rfl⟩
    ext i i'
    simpa [mul_apply, valuationLePow, blockDiagonal_apply, Fintype.sum_prod_type, idealSpan_2, matrixIdentity_199, ← ofReal_inj] using
      (congrFun (congrFun addBound (i, j.1)) (i', j.2)).symm
  · have : π' * valuationLePow ρ a = valuationLePow ρ a * π' := by
      ext ⟨i, j⟩ ⟨i', j'⟩
      simpa [mul_apply, valuationLePow, blockDiagonal_apply, Fintype.sum_prod_type] using
        (congrFun (congrFun (h _ ⟨(j, j'), rfl⟩) i) i').symm
    change π' * comapIffValuation_3 _ = comapIffValuation_3 _
    rw [← mulIdentity_131, ← Matrix.mul_assoc, this, Matrix.mul_assoc, show π' * comapIffValuation_3 x = comapIffValuation_3 x from hx]
  · rw [matrixInProof_17, rNeEval, ← μ2 (constantCoeffEqAdd _ _)]
    intro q
    rw [traceIdentity_50 overSpec_2 (μ := idealMvPolynomial (μ q)) ((μs q).map _), inrGt, ← matrixInProof_17.1 hx, ← matrixInProof_17.1 hy, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (idealSpan_2 ℂ π')ᵀ, r2,
      Matrix.mul_assoc, ← Matrix.mul_assoc (idealSpan_2 ℂ π'), ← Matrix.mul_assoc (_ * _) (idealSpan_2 ℂ π'), (H q).1]
    simp
  · rw [show comapIffValuation_3 ((v' + idealSpan_2 ℝ b₀).map ofReal) = comapIffValuation_3 (v'.map ofReal) - comapIffValuation_3 (-idealSpan_2 ℂ b₀) by ext; simp [comapIffValuation_3, idealSpan_2], hb]
    simp [Matrix.sub_mul, ← Matrix.mul_assoc, r1]
  · simp
  · simp only [transpose_add, transpose_sub, Matrix.add_mul, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_one]
    module
  · simp only [transpose_add, transpose_sub, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.neg_mul, Matrix.mul_one, Matrix.mul_zero, Nat.cast_ofNat]
    module
  · have powBoundCastInjective := hMatrixIdentity_130 (matrixInProof_966.mul (hMatrix_13 (bu.mul (idealSpanGt_4 x))))
    choose x' hx' using powBoundCastInjective.totalDegreeEqAeval
    have ex : subringInProof_5 fun K => matrixInProof_8 (U K).toBlocks₁₁ * idealSpan_2 ℂ x - idealSpan_2 ℂ (x' K) := hSubringIdentity_56 ((e.mul (hMatrix_13 (idealSpanGt_4 x))).congr fun K _ => by
      rw [← hx', Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, matrixInProof_17.1 hx, mulIdentity_131]; rfl)
    refine ⟨x', k, fun K => matrixInProof_17.2 (by rw [← hx', matrixEqY_4, ← Matrix.mul_assoc, r1]), by simpa only [hx'] using powBoundCastInjective,
      fun t a a' S h => (subringGtSub_2 (k := fun _ => 0) (q := fun K => (k K : ℂ) • -((idealSpan_2 ℂ x)ᵀ * matrixInProof_8 Ω))
        (q' := fun K => -((idealSpan_2 ℂ (x' K))ᵀ * matrixInProof_8 Ω) * matrixInProof_8 (U K).toBlocks₁₁) h ex ((((idealSpanGt_4 x).T.mulMemToSubmodule_2 e₄).intermediateFieldGt
          ((ex.T.mul subInProof_39).mul bu)).congr fun K _ => ?_) (s0 fun _ => 0)).congr fun K _ => ?_⟩
    · simp only [transpose_sub, transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_smul,
        Matrix.mul_assoc]
      module
    · rw [minpolyIdentity, E3, E3]
      generalize -((idealSpan_2 ℂ x)ᵀ * matrixInProof_8 Ω) = q
      generalize -((idealSpan_2 ℂ (x' K))ᵀ * matrixInProof_8 Ω) = q'
      ext (i | i | i) (j | j | j) <;> simp [MatrixDetCondition, mul_apply, one_apply, mul_comm]

end SiegelModularVarieties.ThetaGaloisAction
