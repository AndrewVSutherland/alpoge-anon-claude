import P.MumfordTateHeights.SymplecticBlockEmbeddings.ToBlocksFromBlocks
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.ThetaGaloisAction
open Matrix Complex
variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}

def subringInProof_5 {a b : Type} (X : ℕ → Matrix a b ℂ) : Prop :=
  ∀ N : ℕ, 0 < N → ∃ K₀ : ℕ, 0 < K₀ ∧ ∀ K, 0 < K → K₀ ∣ K → ∃ Z, X K = (N : ℂ) • idealMvPolynomial Z
def Bd {a b : Type} (X : ℕ → Matrix a b ℂ) : Prop := ∃ D : ℕ, 0 < D ∧ ∀ K, ∃ Z, (D : ℂ) • X K = idealMvPolynomial Z
section
variable {a b c : Type} {X X' : ℕ → Matrix a b ℂ} {Y : ℕ → Matrix b c ℂ}
theorem addIdentity_530 (A B : Matrix a b ℤ) : idealMvPolynomial (A + B) = idealMvPolynomial A + idealMvPolynomial B := by ext; simp [idealMvPolynomial]
theorem subIdentity_119 (A B : Matrix a b ℤ) : idealMvPolynomial (A - B) = idealMvPolynomial A - idealMvPolynomial B := by ext; simp [idealMvPolynomial]
theorem matrixZsmulEqMulEq (A : Matrix a b ℤ) : idealMvPolynomial (-A) = -idealMvPolynomial A := by ext; simp [idealMvPolynomial]
theorem zsmulEqMulMatrixEq (n : ℤ) (A : Matrix a b ℤ) : idealMvPolynomial (n • A) = (n : ℂ) • idealMvPolynomial A := by ext; simp [idealMvPolynomial, -zsmul_eq_mul]
theorem mulMemEvalCondition [Fintype b] (A : Matrix a b ℤ) (B : Matrix b c ℤ) : idealMvPolynomial (A * B) = idealMvPolynomial A * idealMvPolynomial B := by ext; simp [idealMvPolynomial, mul_apply]
theorem subringEq (A : Matrix a b ℤ) : idealMvPolynomial Aᵀ = (idealMvPolynomial A)ᵀ := rfl
theorem subringInProof_5.congr (h : subringInProof_5 X) (e : ∀ K, 0 < K → X' K = X K) : subringInProof_5 X' := fun N hN =>
  let ⟨K₀, h0, h⟩ := h N hN; ⟨K₀, h0, fun K p q => e K p ▸ h K p q⟩
theorem subringInProof_5.add (h : subringInProof_5 X) (h' : subringInProof_5 X') : subringInProof_5 fun K => X K + X' K := fun N hN => by
  obtain ⟨K₀, h0, h⟩ := h N hN
  obtain ⟨K₁, h1, h'⟩ := h' N hN
  refine ⟨K₀ * K₁, by positivity, fun K p q => ?_⟩
  obtain ⟨Z, e⟩ := h K p ((Dvd.intro _ rfl).trans q)
  obtain ⟨Z', e'⟩ := h' K p ((Dvd.intro_left _ rfl).trans q)
  exact ⟨Z + Z', by rw [addIdentity_530, smul_add, ← e, ← e']⟩
theorem subringInProof_5.existsCharZeroIsAlgClosed (h : subringInProof_5 X) : subringInProof_5 fun K => -X K := fun N hN =>
  let ⟨K₀, h0, h⟩ := h N hN
  ⟨K₀, h0, fun K p q => let ⟨Z, e⟩ := h K p q; ⟨-Z, by rw [matrixZsmulEqMulEq, smul_neg, ← e]⟩⟩
theorem subringInProof_5.intermediateFieldGt (h : subringInProof_5 X) (h' : subringInProof_5 X') : subringInProof_5 fun K => X K - X' K := (h.add h'.existsCharZeroIsAlgClosed).congr fun _ _ => sub_eq_add_neg _ _
theorem subringInProof_5.smImpl {a' b' : Type} (h : subringInProof_5 X) (f : a' → b' → a) (f' : a' → b' → b) :
    subringInProof_5 fun K => Matrix.of fun i j => X K (f i j) (f' i j) := fun N hN =>
  let ⟨K₀, h0, h⟩ := h N hN
  ⟨K₀, h0, fun K p q => let ⟨Z, e⟩ := h K p q; ⟨Matrix.of fun i j => Z (f i j) (f' i j), by simp only [e]; rfl⟩⟩
theorem subringInProof_5.T (h : subringInProof_5 X) : subringInProof_5 fun K => (X K)ᵀ := h.smImpl (fun _ j => j) fun i _ => i
theorem subringInProof_5.evalLePow (h : subringInProof_5 X) {D : ℕ} (hD : 0 < D) : subringInProof_5 fun K => (D : ℂ)⁻¹ • X K := fun N hN => by
  obtain ⟨K₀, h0, h⟩ := h (D * N) (by positivity)
  refine ⟨K₀, h0, fun K p q => (h K p q).imp fun Z e => ?_⟩
  beta_reduce
  rw [e, Nat.cast_mul, mul_smul, inv_smul_smul₀ (by exact_mod_cast hD.ne')]
theorem subringInProof_5.mul [Fintype b] (h : subringInProof_5 X) (h' : Bd Y) : subringInProof_5 fun K => X K * Y K := fun N hN => by
  obtain ⟨D, hD, h'⟩ := h'
  obtain ⟨K₀, h0, h⟩ := h (N * D) (by positivity)
  refine ⟨K₀, h0, fun K p q => ?_⟩
  obtain ⟨Z, e⟩ := h K p q
  obtain ⟨Z', e'⟩ := h' K
  exact ⟨Z * Z', by simp only [e, mulMemEvalCondition, ← e', Matrix.smul_mul, Matrix.mul_smul, Nat.cast_mul, mul_smul]⟩
theorem Bd.smImpl {a' b' : Type} (h : Bd X) (f : a' → b' → a) (f' : a' → b' → b) :
    Bd fun K => Matrix.of fun i j => X K (f i j) (f' i j) :=
  let ⟨D, h0, h⟩ := h
  ⟨D, h0, fun K => let ⟨Z, e⟩ := h K; ⟨Matrix.of fun i j => Z (f i j) (f' i j), by
    ext i j; exact congrFun (congrFun e _) _⟩⟩
theorem Bd.T (h : Bd X) : Bd fun K => (X K)ᵀ := h.smImpl (fun _ j => j) fun i _ => i
theorem Bd.mulMemToSubmodule_2 [Fintype b] (h : Bd X) (h' : subringInProof_5 Y) : subringInProof_5 fun K => X K * Y K :=
  (h'.T.mul h.T).T.congr fun K _ => by simp
theorem onePosAddIdentityGt (Z : ℕ → Matrix a b ℤ) : Bd fun K => idealMvPolynomial (Z K) := ⟨1, one_pos, fun K => ⟨Z K, by simp⟩⟩
theorem Bd.add (h : Bd X) (h' : Bd X') : Bd fun K => X K + X' K := by
  obtain ⟨D, h0, h⟩ := h
  obtain ⟨D', h1, h'⟩ := h'
  refine ⟨D * D', by positivity, fun K => ?_⟩
  obtain ⟨Z, e⟩ := h K
  obtain ⟨Z', e'⟩ := h' K
  exact ⟨(D' : ℤ) • Z + (D : ℤ) • Z', by rw [addIdentity_530, zsmulEqMulMatrixEq, zsmulEqMulMatrixEq, ← e, ← e']; push_cast; module⟩
theorem Bd.natAbsInProof_5 (h : Bd X) (k : ℕ → ℤ) : Bd fun K => (k K : ℂ) • X K :=
  let ⟨D, h0, h⟩ := h
  ⟨D, h0, fun K => let ⟨Z, e⟩ := h K; ⟨k K • Z, by rw [zsmulEqMulMatrixEq, ← e, smul_comm]⟩⟩
theorem Bd.existsCharZeroIsAlgClosed (h : Bd X) : Bd fun K => -X K := by simpa using h.natAbsInProof_5 fun _ => -1
theorem Bd.intermediateFieldGt (h : Bd X) (h' : Bd X') : Bd fun K => X K - X' K := by simpa only [sub_eq_add_neg] using h.add h'.existsCharZeroIsAlgClosed
theorem Bd.evalLePow (h : Bd X) {E : ℕ} (hE : 0 < E) : Bd fun K => (E : ℂ)⁻¹ • X K :=
  let ⟨D, h0, h⟩ := h
  ⟨D * E, by positivity, fun K => (h K).imp fun Z e => by
    rw [Nat.cast_mul, mul_smul, smul_inv_smul₀ (by exact_mod_cast hE.ne'), e]⟩
theorem Bd.mul [Fintype b] (h : Bd X) (h' : Bd Y) : Bd fun K => X K * Y K := by
  obtain ⟨D, h0, h⟩ := h
  obtain ⟨D', h1, h'⟩ := h'
  refine ⟨D * D', by positivity, fun K => ?_⟩
  obtain ⟨Z, e⟩ := h K
  obtain ⟨Z', e'⟩ := h' K
  exact ⟨Z * Z', by simp only [mulMemEvalCondition, ← e, ← e', Matrix.smul_mul, Matrix.mul_smul, Nat.cast_mul, smul_smul, mul_comm]⟩
theorem aGt_2 {A : Matrix a b ℂ} (h : subringInProof_5 fun K => A - X K) (h' : Bd X) : Bd fun _ => A := by
  obtain ⟨K, h0, h⟩ := h 1 one_pos
  obtain ⟨Z, e⟩ := h K h0 dvd_rfl
  obtain ⟨D, hD, h⟩ := h'.add (onePosAddIdentityGt fun _ => Z)
  refine ⟨D, hD, fun _ => (h K).imp fun Z' e' => ?_⟩
  rw [← e', show A = X K + idealMvPolynomial Z by simpa [sub_eq_iff_eq_add'] using e]
theorem subIffIdentity {A B : ℕ → Matrix a b ℤ} (h : ∀ K, 0 < K → MatrixAddSubgroupCondition_5 K (A K) (B K)) : subringInProof_5 fun K => idealMvPolynomial (A K) - idealMvPolynomial (B K) :=
  fun N hN => ⟨N, hN, fun K p q => by
    choose Z hZImpl using fun i j => (Int.natCast_dvd_natCast.2 q).trans (h K p i j)
    exact ⟨Matrix.of Z, by beta_reduce; rw [← subIdentity_119]; ext i j; simp [idealMvPolynomial, hZImpl, -Matrix.sub_apply]⟩⟩
theorem castInjectiveSubring {A B Z : Matrix a b ℤ} {N : ℕ} (h : idealMvPolynomial A - idealMvPolynomial B = (N : ℂ) • idealMvPolynomial Z) : MatrixAddSubgroupCondition_5 N A B := fun i j =>
  ⟨Z i j, Int.cast_injective (α := ℂ) (by simpa [idealMvPolynomial] using congrFun (congrFun h i) j)⟩
theorem subringInProof_5.aevalIff {A : Matrix a b ℂ} (h : subringInProof_5 fun _ => A) : A = 0 := by
  obtain ⟨K, h0, h1⟩ := h 1 one_pos
  obtain ⟨Z, rfl⟩ := h1 K h0 dvd_rfl
  ext i j
  have : Z i j = 0 := aEqZero_12 fun N hN => by
    obtain ⟨K, h0, h1⟩ := h N hN
    obtain ⟨Z', e⟩ := h1 K h0 dvd_rfl
    exact ⟨Z' i j, Int.cast_injective (α := ℂ) (by simpa [idealMvPolynomial] using congrFun (congrFun e i) j)⟩
  simp [idealMvPolynomial, this]
end

def QuotientSetoidCarrier (Ω : Matrix ι ι ℤ) (σ : ℂ ≃+* ℂ) (Θ carrierInProof : (ι → ℂ) → ℂ) (u : ℕ → Matrix ι ι ℤ) : Prop :=
  ∀ (N : ℕ) (y p q : ι → ℂ) (a b : ℂ), 0 < N → dEqAdd y → dEqAdd p → dEqAdd q → submonoidInProof_3 Ω σ Θ carrierInProof u (2 * N) y p a →
    submonoidInProof_3 Ω σ Θ carrierInProof u (2 * N) y q b → ∃ v ∈ addSubgroupInProof_5 ι, q = p + (2 * N : ℂ) • v ∧ b = a * ex (-(N * subringIdentity Ω v p))
omit [DecidableEq ρ] in
theorem matrixEqSubringIdentity_5 (p q : Matrix ι ρ ℂ) (m : ρ → ℂ) : m ⬝ᵥ (pᵀ * matrixInProof_8 Ω * q) *ᵥ m = subringIdentity Ω (p *ᵥ m) (q *ᵥ m) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec m, vecMul_transpose, subringIdentity]
theorem traceLeR {χ₁ χ₂ centerInvariantMatrix_3 centerInvariantMatrix_4 : (ι → ℤ) → ℂ} {J₁ J₂ J₁' centerInvariantMatrix : Matrix ι ι ℝ} {carrierInProof_14 hOneNeZero centerInvariantMatrix_2 carrierInProof_37 : (ι → ℂ) → ℂ}
    {u₁ lamSubmodule : ℕ → Matrix ι ι ℤ} (D₁ : BaseRedAlgebraMapOnFunData Ω χ₁ J₁ carrierInProof_14) (D₂ : BaseRedAlgebraMapOnFunData Ω χ₂ J₂ hOneNeZero) (D₁' : BaseRedAlgebraMapOnFunData Ω centerInvariantMatrix_3 J₁' centerInvariantMatrix_2)
    (D₂' : BaseRedAlgebraMapOnFunData Ω centerInvariantMatrix_4 centerInvariantMatrix carrierInProof_37) (h₁ : MatrixExpSymHNData Ω σ carrierInProof_14 centerInvariantMatrix_2 u₁) (h₂ : MatrixExpSymHNData Ω σ hOneNeZero carrierInProof_37 lamSubmodule) {κ₁ κ₂ : ℂ}
    (v₁ : Val σ carrierInProof_14 centerInvariantMatrix_2 u₁ κ₁) (v₂ : Val σ hOneNeZero carrierInProof_37 lamSubmodule κ₂) (submoduleEqM : QuotientSetoidCarrier Ω σ hOneNeZero carrierInProof_37 lamSubmodule) {A A' : Matrix ι ι ℤ} {D : ℕ} (hD : 0 < D)
    (hA : Aᵀ * Ω * A = ((D : ℤ) ^ 2) • Ω) (hJImpl : matrixInProof_6 A * J₁ = J₂ * matrixInProof_6 A) (hB : A'ᵀ * Ω * A' = ((D : ℤ) ^ 2) • Ω)
    (link : ∀ N, 0 < N → expSym N (lamSubmodule N * A) (A' * u₁ N)) {v v' w w' b : Matrix ι ρ ℂ} {s s' t t' c : Matrix ρ ρ ℂ}
    {γ β : Matrix ι ι ℂ} (hγ : γ = (D : ℂ)⁻¹ • matrixInProof_8 A) (hβ : β = (D : ℂ)⁻¹ • matrixInProof_8 A') (subringInProof_510 : subringInProof_28 v') (subringInProof_507 : subringInProof_28 w) (castHomEqIffEq : subringInProof_28 w')
    (hb : Bd fun _ => b) (hc : Bd fun _ => c) (hw : w = γ * v + b)
    (ht : ∀ m, m ⬝ᵥ t *ᵥ m = m ⬝ᵥ (s + c - bᵀ * matrixInProof_8 Ω * (γ * v)) *ᵥ m) {k : ℕ → ℤ}
    (hk : ∀ K : ℕ, 0 < K → σ (ex (1 / K)) = ex (k K / K)) {B B' : ℕ → Matrix ι ρ ℤ} {C C' : ℕ → Matrix ρ ρ ℤ}
    (l₁ : SubmoduleValuationConditionCondition Ω σ carrierInProof_14 centerInvariantMatrix_2 u₁ κ₁ v v' s s' B C) (l₂ : SubmoduleValuationConditionCondition Ω σ hOneNeZero carrierInProof_37 lamSubmodule κ₂ w w' t t' B' C') {Δ : ℕ → Matrix ρ ρ ℂ}
    (hΔ : ∀ K, Δ K = t' - s' + (w' - β * v')ᵀ * matrixInProof_8 Ω * (β * (v' - idealMvPolynomial (B K))) + idealMvPolynomial (C K) +
      (idealMvPolynomial (B' K))ᵀ * matrixInProof_8 Ω * (matrixInProof_8 (lamSubmodule K) * b) - (k K : ℂ) • c - idealMvPolynomial (C' K)) :
    (subringInProof_5 fun K => w' - β * v' - (idealMvPolynomial (B' K) + matrixInProof_8 (lamSubmodule K) * b - β * idealMvPolynomial (B K))) ∧ subringInProof_5 fun K => Δ K + (Δ K)ᵀ := by
  obtain ⟨N₀, h0, H⟩ := frameSubring D₁ D₂ D₁' D₂' h₁ h₂ v₁ v₂ hD hA hJImpl hB link
  obtain ⟨d, hd, hb⟩ := hb
  obtain ⟨d', hd', hc⟩ := hc
  obtain ⟨b₀, hb⟩ := hb 0
  obtain ⟨c₀, hc⟩ := hc 0
  have F := D₁.form
  have sβ := matrixIdentity_233 hD hB
  rw [← hβ] at sβ
  have rβ : subringInProof_28 β := fun i j => by simp [hβ, matrixIdentity_70]
  have main : ∀ N K : ℕ, 0 < N → 0 < K → 2 * (2 * (N * (d * d')) * N₀) ^ 2 ∣ K → ∀ m, (N : ℂ) • m ∈ addSubgroupInProof_5 ρ →
      (∃ l ∈ addSubgroupInProof_5 ι, (w' - β * v' - (idealMvPolynomial (B' K) + matrixInProof_8 (lamSubmodule K) * b - β * idealMvPolynomial (B K))) *ᵥ m = (N : ℂ) • l) ∧
        ex (m ⬝ᵥ Δ K *ᵥ m / 2) = 1 := fun N K hN hK hRangeNotMem m hm => by
    have z : ∀ {a : Type} (x : Matrix a ρ ℂ) (x₀) (e e' : ℕ), (e : ℂ) • x = idealMvPolynomial x₀ →
        ((N * (e * e') : ℕ) : ℂ) • x *ᵥ m ∈ addSubgroupInProof_5 a := fun x x₀ e e' h => by
      have := addSubgroupMembership_4 e' (addSubgroupMembership_10 x₀ hm)
      rw [← h, smul_mulVec, smul_smul, smul_smul] at this
      convert this using 2; push_cast; ring
    have subringInProof_19 := z b b₀ d d' hb
    have zc := z c c₀ d' d hc
    rw [mul_comm d'] at zc
    have hM : 0 < N * (d * d') := by positivity
    have sumSubDistribSubEqAddNegGt : N ∣ N * (d * d') := Dvd.intro _ rfl
    generalize N * (d * d') = M at *
    replace hm := addSubgroupMembership_3 sumSubDistribSubEqAddNegGt hm
    have d2 : 2 * (2 * M) ^ 2 ∣ K := (polynomialDvdP_2 (Dvd.intro _ rfl)).trans hRangeNotMem
    have d1 : M ∣ 2 * M := Dvd.intro_left _ rfl
    have zMod_10 := rangeCast.rangeInclusion ⟨M, hM, hm⟩
    have p1 := (H (2 * M) _ _ _ (by omega) (l₁ _ K hK hRangeNotMem m (addSubgroupMembership_3 (d1.mul_right _) hm))).algebraicIndependentEqZero h₂ F (by omega)
      (addSubgroupMembership_3 d1 subringInProof_19)
    obtain ⟨ν, hν, hEquiv_2⟩ := (h₂.zModIdentity _ _ hK d2).matrixIdentity_175 (polynomialDvdP_2 d1) subringInProof_19
    have zzImpl := matrixMemAddSubgroup (lamSubmodule (2 * (2 * M) ^ 2)) subringInProof_19
    rw [← smul_mulVec, ← smul_mulVec, ← hγ, ← hβ, mulVec_mulVec m γ, ← add_mulVec, ← hw] at p1
    obtain ⟨l, hl, e1, e2⟩ := submoduleEqM M _ _ _ _ _ hM (subringInProof_507.inlIdentity zMod_10) ((rβ.inlIdentity ((subringInProof_510.intermediateFieldGt (subringInProof_328 _)).inlIdentity zMod_10)).add (rangeCast.rangeInclusion ⟨M, hM, zzImpl⟩))
      ((castHomEqIffEq.intermediateFieldGt (subringInProof_328 _)).inlIdentity zMod_10) p1 (l₂ _ K hK d2 m (addSubgroupMembership_3 d1 hm))
    have hLeSupOfLeLeftIdentity := addSubgroupMembership_10 (B' K) hm
    obtain ⟨n₁, h1⟩ := subringIdentityEqN Ω hl hLeSupOfLeLeftIdentity
    obtain ⟨n₂, h2⟩ := subringIdentityEqN Ω hl zzImpl
    obtain ⟨n₃, h3⟩ := subringIdentityEqN Ω hν hLeSupOfLeLeftIdentity
    have s1 : σ (ex (m ⬝ᵥ t *ᵥ m / 2)) = σ (ex (m ⬝ᵥ s *ᵥ m / 2)) * ex (k K * (m ⬝ᵥ c *ᵥ m) / 2) *
        σ (ex (-subringIdentity Ω (b *ᵥ m) ((γ * v) *ᵥ m) / 2)) := by
      rw [← mulIdentity_523 hK ((polynomialDvdP_2 d1).trans d2) (hk K hK) hm zc, ← map_mul, ← map_mul, ← addEqMul, ← addEqMul, ht, sub_mulVec,
        add_mulVec, dotProduct_sub, dotProduct_add, matrixEqSubringIdentity_5]
      congr 2; ring
    have alg : ∀ {E E' G H I a a' : ℂ}, a ≠ 0 → a' ≠ 0 →
        κ₂ * ex E / (a * ex I * a') = κ₁ * ex E' / a * κ₂ / κ₁ * ex G / a' * ex H → ex E = ex (E' + G + H + I) :=
      fun {E E' G H I a a'} p q h => by
        have := valueNeZero I
        have := v₁.1
        have := v₂.1
        simp only [addEqMul]; field_simp at h; linear_combination h
    rw [s1] at e2
    obtain ⟨n, hn⟩ := expIdentity_7 (alg ((map_ne_zero σ).2 (valueNeZero _)) ((map_ne_zero σ).2 (valueNeZero _)) e2)
    have oneMemPow : subringIdentity Ω (idealMvPolynomial (B K) *ᵥ m) (v' *ᵥ m) = subringIdentity Ω (β *ᵥ idealMvPolynomial (B K) *ᵥ m) (β *ᵥ v' *ᵥ m) := by rw [subringIdentityEqMatrix, sβ, subringIdentity]
    rw [oneMemPow] at hn
    simp only [hΔ, add_mulVec, sub_mulVec, smul_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, matrixEqSubringIdentity_5] at hn e1 ⊢
    simp only [← mulVec_mulVec, sub_mulVec, mulVec_sub] at hn e1 ⊢
    rw [sub_eq_iff_eq_add.1 e1] at hn ⊢
    rw [hEquiv_2] at hn h2 ⊢
    generalize β *ᵥ v' *ᵥ m = V at *
    generalize β *ᵥ idealMvPolynomial (B K) *ᵥ m = X at *
    generalize idealMvPolynomial (B' K) *ᵥ m = Y at *
    generalize matrixInProof_8 (lamSubmodule K) *ᵥ b *ᵥ m = Z at *
    obtain ⟨e, rfl⟩ := sumSubDistribSubEqAddNegGt
    refine ⟨⟨_, addSubgroupMembership_4 (2 * e) (add_mem hl hν), by push_cast; module⟩, (mulOneMulRightCancelEq (n + n₁ - n₂ + n₃) ?_).trans oneIdentity⟩
    have c1 := F.specIdentity_2 Y l
    have c2 := F.specIdentity_2 Y ν
    have c3Impl := F.self Y
    have ofNatCond := F.self X
    simp only [subringIdentity, mulVec_add, mulVec_sub, mulVec_smul, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul] at hn h1 h2 h3 c1 c2 c3Impl ofNatCond ⊢
    push_cast at hn h1 h2 h3 ⊢
    linear_combination hn + h1 - h2 + h3 - N * e * c1 - N * e * c2 - c3Impl / 2 + ofNatCond / 2
  refine ⟨fun N hN => ⟨2 * (2 * (N * (d * d')) * N₀) ^ 2, by positivity, fun K hK hd => ?_⟩,
    fun N hN => ⟨2 * (2 * (N * (d * d')) * N₀) ^ 2, by positivity, fun K hK hd => ?_⟩⟩
  · choose l hl e using fun j => (main N K hN hK hd _ (addSubgroupMembership_4 N (addSubgroupMembership_2 (Pi.single j 1)))).1
    choose z hz using hl
    refine ⟨(Matrix.of z)ᵀ, ?_⟩
    ext i j
    have := congrFun (e j) i
    rw [← hz] at this
    simpa [mulVec, dotProduct, matrixMatrixEq, Pi.single_apply, idealMvPolynomial] using this
  · choose z hz using addEqMul_48 hN fun m hm => (main N K hN hK hd m hm).2
    exact ⟨(2 : ℤ) • Matrix.of z, by ext i j; simp [idealMvPolynomial, hz, -zsmul_eq_mul]; ring⟩

def MvPolynomialIdealCondition (Ω : Matrix ι ι ℤ) (γ : Matrix ι ι ℂ) (b : Matrix ι ρ ℂ) (c : Matrix ρ ρ ℂ) : M3Impl ι ρ ℂ :=
  MatrixDetCondition γ b (-(bᵀ * matrixInProof_8 Ω * γ)) 1 (c - (2 : ℂ)⁻¹ • (bᵀ * matrixInProof_8 Ω * b))
omit [DecidableEq ι] in
theorem mulEqAdd_57 {R : Type} [CommRing R] (a a' : Matrix ι ι R) (b b' : Matrix ι ρ R) (q q' : Matrix ρ ι R) (k k' : R)
    (c c' : Matrix ρ ρ R) : MatrixDetCondition a b q k c * MatrixDetCondition a' b' q' k' c' =
      MatrixDetCondition (a * a') (a * b' + b) (q * a' + k • q') (k * k') (q * b' + k • c' + c) := by
  ext (i | i | i) (j | j | j) <;> simp [MatrixDetCondition, mul_apply, one_apply, add_assoc]
omit [Fintype ι] [DecidableEq ι] [Fintype ρ] in
theorem subringGtSub_2 {a a' : ℕ → Matrix ι ι ℂ} {b b' : ℕ → Matrix ι ρ ℂ} {q q' : ℕ → Matrix ρ ι ℂ} {k : ℕ → ℂ}
    {c c' : ℕ → Matrix ρ ρ ℂ} (h1 : subringInProof_5 fun K => a K - a' K) (h2 : subringInProof_5 fun K => b K - b' K) (h3 : subringInProof_5 fun K => q K - q' K)
    (h4 : subringInProof_5 fun K => c K - c' K) :
    subringInProof_5 fun K => MatrixDetCondition (a K) (b K) (q K) (k K) (c K) - MatrixDetCondition (a' K) (b' K) (q' K) (k K) (c' K) := fun N hN => by
  obtain ⟨K₁, p1, h1⟩ := h1 N hN
  obtain ⟨K₂, p2, h2⟩ := h2 N hN
  obtain ⟨K₃, p3Impl, h3⟩ := h3 N hN
  obtain ⟨mvPolynomialInProof_61, primrecGtPair, h4⟩ := h4 N hN
  refine ⟨K₁ * K₂ * (K₃ * mvPolynomialInProof_61), by positivity, fun K p d => ?_⟩
  obtain ⟨Z₁, e1⟩ := h1 K p (((Dvd.intro _ rfl).mul_right _).trans d)
  obtain ⟨Z₂, e2⟩ := h2 K p (((Dvd.intro_left _ rfl).mul_right _).trans d)
  obtain ⟨Z₃, e3Impl⟩ := h3 K p (((Dvd.intro _ rfl).mul_left _).trans d)
  obtain ⟨hBoth_2, e4⟩ := h4 K p (((Dvd.intro_left _ rfl).mul_left _).trans d)
  refine ⟨fromBlocks Z₁ (fromCols 0 Z₂) (fromRows Z₃ 0) (fromBlocks 0 hBoth_2 0 0), ?_⟩
  ext (i | i | i) (j | j | j) <;> first
    | exact congrFun (congrFun e1 i) j | exact congrFun (congrFun e2 i) j | exact congrFun (congrFun e3Impl i) j
    | exact congrFun (congrFun e4 i) j | simp [MatrixDetCondition, idealMvPolynomial]
omit [Fintype ι] [DecidableEq ι] [Fintype ρ] in
theorem mvPolynomialMatGt {a : ℕ → Matrix ι ι ℂ} {b : ℕ → Matrix ι ρ ℂ} {q : ℕ → Matrix ρ ι ℂ} {c : ℕ → Matrix ρ ρ ℂ}
    (h1 : Bd a) (h2 : Bd b) (h3 : Bd q) (h4 : Bd c) : Bd fun K => MatrixDetCondition (a K) (b K) (q K) 1 (c K) := by
  obtain ⟨K₁, p1, h1⟩ := h1
  obtain ⟨K₂, p2, h2⟩ := h2
  obtain ⟨K₃, p3Impl, h3⟩ := h3
  obtain ⟨mvPolynomialInProof_61, primrecGtPair, h4⟩ := h4
  refine ⟨K₁ * K₂ * K₃ * mvPolynomialInProof_61, by positivity, fun K => ?_⟩
  obtain ⟨Z₁, e1⟩ := h1 K
  obtain ⟨Z₂, e2⟩ := h2 K
  obtain ⟨Z₃, e3Impl⟩ := h3 K
  obtain ⟨hBoth_2, e4⟩ := h4 K
  simp only [← Matrix.ext_iff, idealMvPolynomial, map_apply, Matrix.smul_apply, smul_eq_mul] at e1 e2 e3Impl e4
  refine ⟨fromBlocks ((K₂ * K₃ * mvPolynomialInProof_61 : ℤ) • Z₁) (fromCols 0 ((K₁ * K₃ * mvPolynomialInProof_61 : ℤ) • Z₂)) (fromRows ((K₁ * K₂ * mvPolynomialInProof_61 : ℤ) • Z₃) 0)
    (fromBlocks (diagonal fun _ => K₁ * K₂ * K₃ * mvPolynomialInProof_61) ((K₁ * K₂ * K₃ : ℤ) • hBoth_2) 0 (diagonal fun _ => K₁ * K₂ * K₃ * mvPolynomialInProof_61)), ?_⟩
  ext (i | i | i) (j | j | j) <;> simp [MatrixDetCondition, idealMvPolynomial, -zsmul_eq_mul, ← e1, ← e2, ← e3Impl, ← e4, one_apply, diagonal_apply] <;> ring
theorem matrixGt_17 (Z : ℕ → Matrix ι ι ℤ) : Bd fun K => matrixInProof_8 (Z K) := onePosAddIdentityGt Z
theorem matrixGtTwoPosGt {γ : ℕ → Matrix ι ι ℂ} {b : ℕ → Matrix ι ρ ℂ} {c : ℕ → Matrix ρ ρ ℂ} (h1 : Bd γ) (h2 : Bd b) (h3 : Bd c) :
    Bd fun K => MvPolynomialIdealCondition Ω (γ K) (b K) (c K) :=
  mvPolynomialMatGt h1 h2 ((h2.T.mul (matrixGt_17 fun _ => Ω)).mul h1).existsCharZeroIsAlgClosed
    (h3.intermediateFieldGt (by simpa using ((h2.T.mul (matrixGt_17 fun _ => Ω)).mul h2).evalLePow two_pos))
theorem subalgebraInProof_6.smImpl {Θ carrierInProof : (ι → ℂ) → ℂ} {v v' : Matrix ι ρ ℂ} {s s' : Matrix ρ ρ ℂ} {U : ℕ → M3Impl ι ρ ℤ}
    (M : subalgebraInProof_6 Ω σ Θ carrierInProof v v' s s' U) (F : SubfieldWittVectorCondition Ω) {k : ℕ → ℤ} (hk : ∀ K : ℕ, 0 < K → σ (ex (1 / K)) = ex (k K / K)) :
    (subringInProof_5 fun K => matrixInProof_8 (U K) - MatrixDetCondition (matrixInProof_8 (U K).toBlocks₁₁) (idealMvPolynomial (matrixInProof_154 (U K)))
      (-((idealMvPolynomial (matrixInProof_154 (U K)))ᵀ * matrixInProof_8 Ω * matrixInProof_8 (U K).toBlocks₁₁)) (k K) (idealMvPolynomial (matrixInProof_157 (U K)))) ∧
    (subringInProof_5 fun K => (matrixInProof_8 (U K).toBlocks₁₁)ᵀ * matrixInProof_8 Ω * matrixInProof_8 (U K).toBlocks₁₁ - (k K : ℂ) • matrixInProof_8 Ω) ∧
    subringInProof_5 fun K => idealMvPolynomial (matrixInProof_157 (U K)) - (idealMvPolynomial (matrixInProof_157 (U K)))ᵀ + (idealMvPolynomial (matrixInProof_154 (U K)))ᵀ * matrixInProof_8 Ω * idealMvPolynomial (matrixInProof_154 (U K)) := by
  choose! l a b c d using fun K (hK : 0 < K) => M.existsNumberFieldFinrank F hK
  have e := fun K hK => zModEqB hK ((a K hK).symm.trans (hk K hK))
  refine ⟨(subIffIdentity (B := fun K => onePoint_2 Ω _ _ (k K) _) fun K hK => subalgebraIffIdeal.2 ((subalgebraIffIdeal.1 (b K hK)).trans ?_)).congr
    fun K _ => by rw [← matrixIdentity_527]; rfl, (subIffIdentity (B := fun K => k K • Ω) fun K hK =>
      subalgebraIffIdeal.2 ((subalgebraIffIdeal.1 (c K hK)).trans ?_)).congr fun K _ => by rw [mulMemEvalCondition, mulMemEvalCondition, zsmulEqMulMatrixEq]; rfl,
    (subIffIdentity d).congr fun K _ => by rw [subIdentity_119, matrixZsmulEqMulEq, mulMemEvalCondition, mulMemEvalCondition, sub_neg_eq_add]; rfl⟩
  · simp only [onePoint_2, matrixZModEqCastRingHom, oneApplyApplyIteEq_2, eq_intCast, e K hK]
  · rw [matrixZModEqZMod, matrixZModEqZMod, e K hK]
theorem subringGtMatrix_2 {χ₁ χ₂ centerInvariantMatrix_3 centerInvariantMatrix_4 : (ι → ℤ) → ℂ} {J₁ J₂ J₁' centerInvariantMatrix : Matrix ι ι ℝ} {carrierInProof_14 hOneNeZero centerInvariantMatrix_2 carrierInProof_37 : (ι → ℂ) → ℂ}
    (D₁ : BaseRedAlgebraMapOnFunData Ω χ₁ J₁ carrierInProof_14) (D₂ : BaseRedAlgebraMapOnFunData Ω χ₂ J₂ hOneNeZero) (D₁' : BaseRedAlgebraMapOnFunData Ω centerInvariantMatrix_3 J₁' centerInvariantMatrix_2) (D₂' : BaseRedAlgebraMapOnFunData Ω centerInvariantMatrix_4 centerInvariantMatrix carrierInProof_37)
    (F₂ : MatrixInjAddSubgroupFromBlocksData Ω hOneNeZero) (F₂' : MatrixInjAddSubgroupFromBlocksData Ω carrierInProof_37) {v v' w w' b b' : Matrix ι ρ ℂ} {s s' t t' c c' : Matrix ρ ρ ℂ}
    {U₁ U₂ : ℕ → M3Impl ι ρ ℤ} (M₁ : subalgebraInProof_6 Ω σ carrierInProof_14 centerInvariantMatrix_2 v v' s s' U₁) (M₂ : subalgebraInProof_6 Ω σ hOneNeZero carrierInProof_37 w w' t t' U₂)
    {A A' : Matrix ι ι ℤ} {D : ℕ} (hD : 0 < D) (hA : Aᵀ * Ω * A = ((D : ℤ) ^ 2) • Ω) (hJImpl : matrixInProof_6 A * J₁ = J₂ * matrixInProof_6 A)
    (hB : A'ᵀ * Ω * A' = ((D : ℤ) ^ 2) • Ω)
    (link : ∀ N, 0 < N → expSym N ((U₂ N).toBlocks₁₁ * A) (A' * (U₁ N).toBlocks₁₁)) {γ β : Matrix ι ι ℂ}
    (hγ : γ = (D : ℂ)⁻¹ • matrixInProof_8 A) (hβ : β = (D : ℂ)⁻¹ • matrixInProof_8 A') (subringInProof_510 : subringInProof_28 v') (subringInProof_507 : subringInProof_28 w) (castHomEqIffEq : subringInProof_28 w')
    (hb : Bd fun _ => b) (hc : Bd fun _ => c) (sc : c.IsSymm) (sc' : c'.IsSymm) (hw : w = γ * v + b)
    (ht : t = s + (c + (2 : ℂ)⁻¹ • ((γ * v)ᵀ * matrixInProof_8 Ω * b - bᵀ * matrixInProof_8 Ω * (γ * v)))) (hw' : w' = β * v' + b')
    (ht' : t' = s' + (c' + (2 : ℂ)⁻¹ • ((β * v')ᵀ * matrixInProof_8 Ω * b' - b'ᵀ * matrixInProof_8 Ω * (β * v')))) :
    (Bd fun _ => b') ∧ (Bd fun _ => c') ∧ subringInProof_5 fun K => matrixInProof_8 (U₂ K) * MvPolynomialIdealCondition Ω γ b c - MvPolynomialIdealCondition Ω β b' c' * matrixInProof_8 (U₁ K) := by
  have F := D₁.form
  obtain ⟨κ₁, V₁⟩ := M₁.am.val
  obtain ⟨κ₂, V₂⟩ := M₂.am.val
  obtain ⟨v₁, h₁, l₁⟩ := M₁.valGt D₁' V₁
  obtain ⟨v₂, h₂, l₂⟩ := M₂.valGt D₂' V₂
  choose! k hk using fun K (hK : 0 < K) => existsNeZeroNe σ hK
  have S : MatrixValFromBlocksData Ω σ hOneNeZero carrierInProof_37 _ κ₂ := ⟨⟨_, _, D₂⟩, ⟨_, _, D₂'⟩, h₂, v₂, F₂, F₂'⟩
  obtain ⟨e₃, hEvalEqAeval⟩ := traceLeR D₁ D₂ D₁' D₂' h₁ h₂ v₁ v₂ (fun N _ _ _ _ _ hN => S.toPIdentity hN) hD hA hJImpl hB link hγ hβ subringInProof_510 subringInProof_507 castHomEqIffEq
    hb hc hw (fun m => by
      simp only [ht, add_mulVec, sub_mulVec, smul_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, matrixEqSubringIdentity_5,
        smul_eq_mul]
      linear_combination (1 / 2) * F.specIdentity_2 (b *ᵥ m) ((γ * v) *ᵥ m)) hk l₁ l₂ fun _ => rfl
  obtain ⟨n₁, -, f₁⟩ := M₁.smImpl F hk
  obtain ⟨n₂, e₄, f₂⟩ := M₂.smImpl F hk
  have e₁ : subringInProof_5 fun K => matrixInProof_8 (U₂ K).toBlocks₁₁ * γ - β * matrixInProof_8 (U₁ K).toBlocks₁₁ :=
    ((subIffIdentity link).evalLePow hD).congr fun K _ => by rw [hγ, hβ, mulMemEvalCondition, mulMemEvalCondition, smul_sub, mul_smul_comm, smul_mul_assoc]; rfl
  have hMatrixIdentity_67 : Bd fun _ : ℕ => γ := hγ ▸ (matrixGt_17 fun _ => A).evalLePow hD
  have hMatrixGtIdentity_2 : Bd fun _ : ℕ => β := hβ ▸ (matrixGt_17 fun _ => A').evalLePow hD
  have sβ : ∀ {a : Type} (Z : Matrix ι a ℂ), βᵀ * (matrixInProof_8 Ω * (β * Z)) = matrixInProof_8 Ω * Z := fun Z => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hβ, matrixIdentity_233 hD hB]
  have hO : (matrixInProof_8 Ω)ᵀ = -matrixInProof_8 Ω := by rw [← matrixIdentity_75, F.equivPerm_3, map_neg]
  have subInProof_39 := matrixGt_17 fun _ => Ω
  have bu := matrixGt_17 fun K => (U₁ K).toBlocks₁₁
  have containsSpecialLinear_16 := matrixGt_17 fun K => (U₂ K).toBlocks₁₁
  have mvPolynomialBound_3 := onePosAddIdentityGt fun K => matrixInProof_154 (U₁ K)
  have toNNRealInProof_4 := onePosAddIdentityGt fun K => matrixInProof_154 (U₂ K)
  have boundedDegreeMvPolynomial_6 := onePosAddIdentityGt fun K => matrixInProof_157 (U₁ K)
  have cardFactorial_2 := onePosAddIdentityGt fun K => matrixInProof_157 (U₂ K)
  simp only [hw', ht', add_sub_cancel_left] at e₃ hEvalEqAeval
  have matrixInProof_86 := toNNRealInProof_4.add (containsSpecialLinear_16.mul hb)
  have hAddEqMatrixIdentity := aGt_2 e₃ (matrixInProof_86.intermediateFieldGt (hMatrixGtIdentity_2.mul mvPolynomialBound_3))
  have hPowBound_133 := hAddEqMatrixIdentity.add (hMatrixGtIdentity_2.mul mvPolynomialBound_3)
  have hEvalIdentity_16 : subringInProof_5 fun K => (-((idealMvPolynomial (matrixInProof_154 (U₂ K)))ᵀ * matrixInProof_8 Ω * matrixInProof_8 (U₂ K).toBlocks₁₁) * b +
      (k K : ℂ) • (c - (2 : ℂ)⁻¹ • (bᵀ * matrixInProof_8 Ω * b)) + idealMvPolynomial (matrixInProof_157 (U₂ K))) -
      (-(b'ᵀ * matrixInProof_8 Ω * β) * idealMvPolynomial (matrixInProof_154 (U₁ K)) + (1 : ℂ) • idealMvPolynomial (matrixInProof_157 (U₁ K)) + (c' - (2 : ℂ)⁻¹ • (b'ᵀ * matrixInProof_8 Ω * b'))) :=
    ((((((hEvalEqAeval.intermediateFieldGt ((e₃.T.mul subInProof_39).mul hPowBound_133)).intermediateFieldGt ((matrixInProof_86.T.mul subInProof_39).mulMemToSubmodule_2 e₃)).add f₁).intermediateFieldGt f₂).intermediateFieldGt
      ((hb.T.mulMemToSubmodule_2 e₄).mul hb)).evalLePow two_pos).existsCharZeroIsAlgClosed.congr fun K _ => by
      simp only [transpose_add, transpose_sub, transpose_mul, transpose_smul, transpose_transpose, hO, sc.eq, sc'.eq,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_assoc, sβ, Nat.cast_ofNat]
      module
  have mulMemOfReal : ∀ {X : ℕ → Matrix ρ ρ ℂ}, Bd X → Bd fun K => (2 : ℂ)⁻¹ • X K := fun h => by simpa using h.evalLePow two_pos
  have hToBlocks : Bd fun _ : ℕ => c' := aGt_2 (hEvalIdentity_16.existsCharZeroIsAlgClosed.congr fun K _ => by module)
    (((((((toNNRealInProof_4.T.mul subInProof_39).mul containsSpecialLinear_16).existsCharZeroIsAlgClosed.mul hb).add ((hc.intermediateFieldGt (mulMemOfReal ((hb.T.mul subInProof_39).mul hb))).natAbsInProof_5 k)).add cardFactorial_2).intermediateFieldGt
      ((((hAddEqMatrixIdentity.T.mul subInProof_39).mul hMatrixGtIdentity_2).existsCharZeroIsAlgClosed.mul mvPolynomialBound_3).add boundedDegreeMvPolynomial_6)).add (mulMemOfReal ((hAddEqMatrixIdentity.T.mul subInProof_39).mul hAddEqMatrixIdentity)))
  refine ⟨hAddEqMatrixIdentity, hToBlocks, (((n₂.mul (matrixGtTwoPosGt hMatrixIdentity_67 hb hc)).intermediateFieldGt ((matrixGtTwoPosGt hMatrixGtIdentity_2 hAddEqMatrixIdentity hToBlocks).mulMemToSubmodule_2 n₁)).add (subringGtSub_2 (k := fun K => k K) e₁
    (e₃.existsCharZeroIsAlgClosed.congr fun K _ => ?_) ((((((e₃.T.mul subInProof_39).mul hMatrixGtIdentity_2).mul bu).intermediateFieldGt ((matrixInProof_86.T.mul subInProof_39).mulMemToSubmodule_2 e₁)).add
      ((hb.T.mulMemToSubmodule_2 e₄).mul hMatrixIdentity_67)).congr fun K _ => ?_) hEvalIdentity_16)).congr fun K _ => by
      rw [sub_mul, mul_sub, MvPolynomialIdealCondition, MvPolynomialIdealCondition, mulEqAdd_57, mulEqAdd_57, mul_one, one_mul, sub_sub_sub_comm, sub_add_cancel]⟩
  · module
  · simp only [transpose_add, transpose_sub, transpose_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, sβ]
    module

end SiegelModularVarieties.ThetaGaloisAction
