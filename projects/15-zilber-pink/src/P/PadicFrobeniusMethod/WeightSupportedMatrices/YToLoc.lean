import P.PadicFrobeniusMethod.WeightSupportedMatrices.ModularFormCard

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.A
open Matrix Dt K
open SubgroupZModCondition (isAlgebraicIff)
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank submoduleAddSubmonoid MvPolynomialIsHomogeneousCondition_4 EtaleCoordinates)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p d n M : ℕ} {y y' y'' z z' : MatrixMvPolynomialCondition D.n ℝ} {α β : FlipCondition D.n ℚ} {a b u v : FlipCondition D.n (expAevalIdentity p)}
  {τ τ₂ : ℂ ≃+* ℂ} {w w' : ℕ → FlipCondition D.n ℤ}
theorem expSymIffCastRingHom_3 {A B : FlipCondition n ℤ} : expSym M A B ↔ (Int.castRingHom (ZMod M)).mapMatrix A = (Int.castRingHom (ZMod M)).mapMatrix B :=
  ⟨fun h => Matrix.ext fun i j => ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ M).2 (h i j)).symm,
    fun h i j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ M).1 (congrFun₂ h i j).symm⟩
theorem matrixInProof_338 {A B : FlipCondition n ℤ} (h : expSym M A B) : SubfieldCoprimeCondition M (matrixInProof_10 p (isAlgebraicIff A)) (matrixInProof_10 p (isAlgebraicIff B)) := fun i j q => by
  obtain ⟨z, e⟩ := h i j
  rw [show (matrixInProof_10 p (isAlgebraicIff A) - matrixInProof_10 p (isAlgebraicIff B)) i j q = (((A - B) i j : ℤ) : ℚ_[q.1.1]) by simp [matrixInProof_10, isAlgebraicIff], e, Int.cast_mul, norm_mul,
    Int.cast_natCast]
  exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)
theorem subfieldGtMul (h : subfieldInProof_3 w a) (h' : subfieldInProof_3 w' b) : subfieldInProof_3 (fun N => w N * w' N) (a * b) := fun M m c => by
  have := expSym_2 (mulSubZeroLeOne (fun _ => matrixInProof_126 (w M)) (h' M m c)) (expSym_7 (fun _ => h'.int) (h M m c))
  rwa [← matrixIdentity_17, ← show isAlgebraicIff _ = _ * matrixInProof_3.isAlgebraicIff _ from mulIdentity_7 _ _] at this
theorem tendstoGtMatrix_14 (h : subfieldInProof_3 w a) (k : ∀ N, 0 < N → expSym N (w' N) (w N)) : subfieldInProof_3 w' a := fun M m c => expSym_2 (matrixInProof_338 (k M m)) (h M m c)
theorem matrixEqSubringMonomial_2 (c : ℚ) (α : FlipCondition n ℚ) : matrixInProof_10 p (c • α) = subringMonomial p c • matrixInProof_10 p α := Matrix.ext fun i j => map_mul (subringMonomial p) c (α i j)
theorem denEqOne (l : SrcSubMembershipConstSrcData w w' α β) (m : C.SrcTgtCoreConditionToRData τ y y' w) (h : ∃ A, isAlgebraicIff A = (d : ℚ) • α) : ∃ B, isAlgebraicIff B = (d : ℚ) • β := by
  obtain ⟨d₀, A, B, d0, e, e', l⟩ := l
  obtain ⟨A', h⟩ := h
  obtain ⟨i, -, hi⟩ := C.inv _ _ _ _ m
  have z : ∀ (k : ℕ) (A : FlipCondition D.n ℤ), isAlgebraicIff (k • A) = (k : ℚ) • isAlgebraicIff A := fun k A =>
    (map_nsmul (Int.castRingHom ℚ).mapMatrix k A).trans (Nat.cast_smul_eq_nsmul ℚ k _).symm
  have s : d • A = d₀ • A' := injectiveInProof_5 (by rw [z, z, h, show isAlgebraicIff A = _ from e, smul_comm])
  have t := expSymIffCastRingHom_3.1 (hi d₀ d0)
  have t' := expSymIffCastRingHom_3.1 (l d₀ d0)
  rw [map_mul, map_one, mul_eq_one_comm] at t
  rw [map_mul, map_mul] at t'
  have : expSym d₀ (d • B) 0 := expSymIffCastRingHom_3.2 (by
    rw [map_zero, map_nsmul, ← mul_one (RingHom.mapMatrix _ B), ← t, ← mul_assoc, ← t', ← smul_mul_assoc, ← mul_smul_comm, ← map_nsmul, s,
      map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod d₀), ZMod.natCast_self, zero_smul, mul_zero, zero_mul])
  choose Z hZImpl using this
  refine ⟨of Z, smul_right_injective _ (Nat.cast_ne_zero.2 d0.ne' : (d₀ : ℚ) ≠ 0) ?_⟩
  change (d₀ : ℚ) • _ = (d₀ : ℚ) • _
  rw [smul_comm, ← e', ← z]
  exact (congrArg isAlgebraicIff (Matrix.ext fun i j => (nsmul_eq_mul _ _).trans ((hZImpl i j).symm.trans (sub_zero _)))).trans (z d B)
variable (C τ y y' u) in
def ExistsSingleSubfieldCondition : Prop := u ∈ existsSingle D p 3 ∧ ∃ w, C.SrcTgtCoreConditionToRData τ y y' w ∧ subfieldInProof_3 w u
theorem ExistsSingleSubfieldCondition.X (h : ExistsSingleSubfieldCondition C y y' u τ) : y ∈ D.X ∧ y' ∈ D.X := let ⟨_, _, m, _⟩ := h; ⟨(C.wf _ _ _ _ m).1, (C.wf _ _ _ _ m).2.1⟩
variable [Fact p.Prime]
theorem ExistsSingleSubfieldCondition.mul (h : ExistsSingleSubfieldCondition C y y' u τ) (h' : ExistsSingleSubfieldCondition C y' y'' v τ₂) : ExistsSingleSubfieldCondition C y y'' (v * u) (τ.trans τ₂) :=
  let ⟨k, _, m, l⟩ := h; let ⟨k', _, m', l'⟩ := h'; ⟨mulMemExistsSingle k' k, _, C.mul _ _ _ _ _ _ _ m m', subfieldGtMul l' l⟩
theorem ExistsSingleSubfieldCondition.split (isNonarchimedeanFactorial : ∀ y y' w, C.SrcTgtCoreConditionToRData τ₂ y y' w → ∃ u ∈ existsSingle D p 3, subfieldInProof_3 w u) (h : ExistsSingleSubfieldCondition C y y' u τ) (m : C.SrcTgtCoreConditionToRData (τ.trans τ₂) y y'' w) :
    ∃ v, ExistsSingleSubfieldCondition C y' y'' v τ₂ ∧ subfieldInProof_3 w (v * u) := by
  obtain ⟨-, w₁, m₁, l⟩ := h
  obtain ⟨i, auxTerm, hi⟩ := C.inv _ _ _ _ m₁
  have := C.mul _ _ _ _ _ _ _ auxTerm m
  rw [show τ.symm.trans (τ.trans τ₂) = τ₂ from RingEquiv.ext fun x => by simp] at this
  obtain ⟨v, k, l'⟩ := isNonarchimedeanFactorial _ _ _ this
  exact ⟨v, ⟨k, _, this, l'⟩, tendstoGtMatrix_14 (subfieldGtMul l' l) fun N h => expSymIffCastRingHom_3.2 (by
    rw [mul_assoc, map_mul, expSymIffCastRingHom_3.1 (hi N h), map_one, mul_one])⟩
variable (e : padicAlgCl D C p)
structure TwoFamGenSymData (τ : ℂ ≃+* ℂ) (τ' : e.w.V →+* e.w.V) : Prop where
  co : ∀ x, (τ' x : ℂ) = τ x
  nu : ∀ a, e.v.ν (τ a) = e.v.ν a
  subringInProof_18 : τ (C.ζ 3) = C.ζ 3
  isNonarchimedeanFactorial : ∀ y y' w, C.SrcTgtCoreConditionToRData τ y y' w → ∃ u ∈ existsSingle D p 3, subfieldInProof_3 w u
  sg : ∀ c ∈ e.𝒜 3, ∀ c' ∈ e.𝒜 3, ∀ d α β x x₁ y y' u u₁ E E₁ E' E₁' (k : FlipCondition e.s.N ℂ), DenEqvCondition D D d α → c.subringInProof_3 x y E →
    c'.subringInProof_3 x₁ (algebraicIndependentEqZero α y) E₁ → ExistsSingleSubfieldCondition C y y' u τ → ExistsSingleSubfieldCondition C (algebraicIndependentEqZero α y) (algebraicIndependentEqZero β y') u₁ τ → matrixInProof_10 p β * u = u₁ * matrixInProof_10 p α → c.subringInProof_3 (τ'.comp x) y' E' →
    c'.subringInProof_3 (τ'.comp x₁) (algebraicIndependentEqZero β y') E₁' → E₁ * idealEqFinrank α = k * E → E₁' * idealEqFinrank β = k.map τ * E'
  sp : ∀ M, 0 < M → M.Coprime p → ∀ y y' z z' (u v : FlipCondition D.n (expAevalIdentity p)), ExistsSingleSubfieldCondition C y y' u τ → ExistsSingleSubfieldCondition C z z' v τ → SubfieldCoprimeCondition (3 * M) u v →
    submoduleAddSubmonoid e.w C (3 * M) 0 y z → submoduleAddSubmonoid e.w C (3 * M) 0 y' z'
variable {e} {τ' τ₂' : e.w.V →+* e.w.V}
theorem TwoFamGenSymData.ex (G : TwoFamGenSymData e τ τ') (h : y ∈ D.X) : ∃ y', ∃ u : FlipCondition D.n (expAevalIdentity p), ExistsSingleSubfieldCondition C y y' u τ :=
  let ⟨y', w, m, _⟩ := (C.ex 3 τ three_pos dvd_rfl G.subringInProof_18).1 y h; let ⟨u, k, l⟩ := G.isNonarchimedeanFactorial _ _ _ m; ⟨y', u, k, w, m, l⟩
theorem TwoFamGenSymData.on (G : TwoFamGenSymData e τ τ') {c : EtaleCoordinates e.w C e.s 3} (m : c ∈ e.𝒜 3) {x E} (o : c.subringInProof_3 x y E) (h : ExistsSingleSubfieldCondition C y y' u τ) :
    ∃ E', c.subringInProof_3 (τ'.comp x) y' E' := by
  obtain ⟨-, w, h, -⟩ := h
  obtain ⟨-, X', s, s0, hs⟩ := (C.ex 3 τ three_pos dvd_rfl G.subringInProof_18).2 _ _ _ h (C.wf _ _ _ _ h).2.2.1
  obtain ⟨z, F, o'⟩ := e.matrixInProof_50.all c m (τ'.comp x)
  obtain ⟨i, f, co, -⟩ := e.matrixInProof_50.fn 3 c m
  obtain ⟨⟨-, n, -⟩, t⟩ := co _ _ _ o
  obtain ⟨⟨X, n', -⟩, t'⟩ := co _ _ _ o'
  have n1 := τ.map_ne_zero_iff.2 n
  obtain ⟨γ, g, rfl⟩ := ((C.base 3 three_pos dvd_rfl).1.sep y' X' z X).1 ⟨C.θ 3 z i / (τ (C.θ 3 y i) * s),
    div_ne_zero n' (mul_ne_zero n1 s0), funext fun j => by
      have := (t' j).symm.trans ((G.co _).trans (congrArg τ (t j)))
      rw [map_div₀, div_eq_iff n'] at this
      rw [hs, this, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      field_simp⟩
  exact ⟨_, subringInProof_75 g o'⟩
theorem toLocRingHom (co : ∀ x, (τ' x : ℂ) = τ x) (nu : ∀ a, e.v.ν (τ a) = e.v.ν a) {R : Type} [CommRing R] {x x' : R →+* e.w.V}
    (h : rangeIoiDivisorsImage_2 x x') : rangeIoiDivisorsImage_2 (τ'.comp x) (τ'.comp x') := fun f => e.toLoc.valuationStrictBound_2.2 (by
  rw [RingHom.comp_apply, RingHom.comp_apply, co, co, ← map_sub, nu]; exact e.toLoc.valuationStrictBound_2.1 (h f))
variable (h3 : 3 < p)
include h3
theorem aEqB_69 (h : subfieldInProof_3 w a) (h' : subfieldInProof_3 w b) : a = b := aEqB_6 mvPolynomialIsHomogeneous h3 fun M l => expSym_2 (isSymmInProof (h M l.1 l.2.2)) (h' M l.1 l.2.2)
theorem TwoFamGenSymData.measureInProof_2 (G : TwoFamGenSymData e τ τ') (m : C.SrcTgtCoreConditionToRData τ y y' w) (l : subfieldInProof_3 w u) : ExistsSingleSubfieldCondition C y y' u τ :=
  let ⟨_, k, l'⟩ := G.isNonarchimedeanFactorial _ _ _ m; ⟨aEqB_69 h3 l' l ▸ k, w, m, l⟩
theorem TwoFamGenSymData.natDegreeNeEval (G : TwoFamGenSymData e τ τ') (m : 0 < M) (c : M.Coprime p) (h : ExistsSingleSubfieldCondition C y y' u τ) (X : z ∈ D.X) :
    ∃ z' v, ExistsSingleSubfieldCondition C z z' v τ ∧ SubfieldCoprimeCondition (3 * M) v u := by
  obtain ⟨-, w, h, l⟩ := h
  have m' : 0 < 3 * M := by omega
  obtain ⟨_, -, t⟩ := C.lin _ _ _ _ _ m' (Dvd.intro M rfl) h
  obtain ⟨z', w', h', s⟩ := (t z X).1
  obtain ⟨v, k, l'⟩ := G.isNonarchimedeanFactorial _ _ _ h'
  have c' := (c3Impl h3).mul_left c
  exact ⟨z', v, ⟨k, _, h', l'⟩, expSym_2 (isSymmInProof (l' _ m' c')) (expSym_2 (matrixInProof_338 s) (l _ m' c'))⟩
theorem matrixIdentity_451 (l : SrcSubMembershipConstSrcData w w' α β) (h : subfieldInProof_3 w u) (h' : subfieldInProof_3 w' v) : matrixInProof_10 p β * u = v * matrixInProof_10 p α := by
  obtain ⟨d, A, B, d0, e, e', l⟩ := l
  have k : ∀ A : FlipCondition D.n ℤ, subfieldInProof_3 (fun _ => A) (matrixInProof_10 p (isAlgebraicIff A)) := fun _ _ _ _ => expSym_3
  have := aEqB_69 h3 (subfieldGtMul h' (k A)) (tendstoGtMatrix_14 (subfieldGtMul (k B) h) l)
  have n : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d0.ne'
  rw [← inv_smul_smul₀ n α, ← inv_smul_smul₀ n β, ← e, ← e', matrixEqSubringMonomial_2, matrixEqSubringMonomial_2, smul_mul_assoc, mul_smul_comm]
  exact congrArg (_ • ·) this.symm
variable (fn : YUCondition)
include fn
theorem matrixIdentity_493 (hk : DenEqvCondition D D d α) (h : ExistsSingleSubfieldCondition C y y' u τ) (h' : ExistsSingleSubfieldCondition C (algebraicIndependentEqZero α y) z' v τ) :
    ∃ β, DenEqvCondition D D d β ∧ z' = algebraicIndependentEqZero β y' ∧ matrixInProof_10 p β * u = v * matrixInProof_10 p α := by
  obtain ⟨k, w, m, l⟩ := h
  obtain ⟨-, w', m', l'⟩ := h'
  obtain ⟨d0, -, h1, h2, h4, h5⟩ := addIff_2.1 hk
  obtain ⟨β, g, s, t⟩ := fn D D C C τ α y y' z' w w' h1 m m'
  obtain ⟨β', g', s', -⟩ := fn D D C C τ α⁻¹ _ z' y' w' w h2 m' (by
    rwa [show _ *ᵥ _ = y from (mulIdentity_6 α⁻¹ α y).symm.trans (by rw [mulEqOne_2 hk, adjoinIff])])
  have q := matrixIdentity_451 h3 s l l'
  have i : β' * β = 1 := matrixIdentity_52 (aEqB_35 h3 k.1 (by
    rw [matrixIdentity_17, mul_assoc, q, ← mul_assoc, matrixIdentity_451 h3 s' l' l, mul_assoc, matrixEqOne_8 hk, matrixIdentity_22, mul_one, one_mul]))
  obtain rfl := inv_eq_left_inv i
  exact ⟨β, addIff_2.2 ⟨d0, mul_eq_one_comm.1 i, g, g', denEqOne s m h4, denEqOne s' m' h5⟩, t, q⟩
theorem matrixIdentityMulAssoc (t : SubmoduleSubalgebraMonoConditionData y a z b) (h : ExistsSingleSubfieldCondition C y y' u τ) (h' : ExistsSingleSubfieldCondition C z z' v τ) : SubmoduleSubalgebraMonoConditionData y' (u * a) z' (v * b) := by
  obtain ⟨d, α, c, hk, rfl, rfl⟩ := t
  obtain ⟨β, g, s, q⟩ := matrixIdentity_493 h3 fn hk h h'
  exact ⟨d, β, c, g, s, by rw [← mul_assoc, ← q, mul_assoc]⟩
theorem fixMatrixIdentity (f : e.w.ValuationValuationSubringCondition τ ∨ e.w.IsAlgebraicValuationCondition τ) (co : ∀ x, (τ' x : ℂ) = τ x) (nu : ∀ a, e.v.ν (τ a) = e.v.ν a)
    (isNonarchimedeanFactorial : ∀ y y' w, C.SrcTgtCoreConditionToRData τ y y' w → ∃ u ∈ existsSingle D p 3, subfieldInProof_3 w u) : TwoFamGenSymData e τ τ' := by
  refine ⟨co, nu, (e.oneLtLog.fix τ f).1, isNonarchimedeanFactorial, ?_, ?_⟩
  · rintro c m c' m' d α β x x₁ y y' u u₁ E E₁ E' E₁' k hk o o₁ ⟨j, w, h, l⟩ ⟨-, w₁, h₁, l₁⟩ q
    obtain ⟨β', -, s, -⟩ := fn D D C C τ α y y' _ w w₁ hk.2.1 h h₁
    obtain rfl := matrixIdentity_52 (aEqB_35 h3 j.1 ((matrixIdentity_451 h3 s l l₁).trans q.symm))
    exact e.matrixInProof_50.sg τ τ' f co c m c' m' d α _ x x₁ y y' w w₁ E E₁ E' E₁' k hk o o₁ h h₁ s
  rintro M m c y y' z z' u v ⟨-, w, h, l⟩ ⟨-, w', h', l'⟩ q s
  obtain ⟨a, measureInProof_2, x, E, o⟩ := e.matrixInProof_50.cover M y c (powZeroInProof s)
  obtain ⟨x', E', o', n⟩ := existsSubring_2 o s
  obtain ⟨b, -, ι, -, -, t⟩ := e.matrixInProof_50.sig τ τ' _ y y' w f co h a measureInProof_2
  have m' : 0 < 3 * M := by omega
  have c' := (c3Impl h3).mul_left c
  obtain ⟨_, r⟩ := t x y E y' w o h (expSymIffCastRingHom_3.2 rfl)
  obtain ⟨_, r'⟩ := t x' z E' z' w' o' h' (expSym_12 m' c' (expSym_2 (l' _ m' c') (isSymmInProof (expSym_2 (l _ m' c') q))))
  exact aMemSpectrum r r' fun f => toLocRingHom co nu n _
theorem TwoFamGenSymData.comp (G : TwoFamGenSymData e τ τ') (G' : TwoFamGenSymData e τ₂ τ₂') : TwoFamGenSymData e (τ.trans τ₂) (τ₂'.comp τ') := by
  have sp : ∀ {y y' y'' : MatrixMvPolynomialCondition D.n ℝ} {u v : FlipCondition D.n (expAevalIdentity p)}, ExistsSingleSubfieldCondition C y y' u τ → ExistsSingleSubfieldCondition C y y'' v (τ.trans τ₂) →
      ∃ v', ExistsSingleSubfieldCondition C y' y'' v' τ₂ ∧ v = v' * u := fun h ⟨_, _, m, l⟩ =>
    let ⟨v', s, t⟩ := h.split G'.isNonarchimedeanFactorial m; ⟨v', s, aEqB_69 h3 l t⟩
  refine ⟨fun x => (G'.co _).trans (congrArg τ₂ (G.co x)), fun a => (G'.nu _).trans (G.nu a), (congrArg τ₂ G.subringInProof_18).trans G'.subringInProof_18,
    fun y y' w m => ?_, fun c m c' m' d α β x x₁ y y' u u₁ E E₁ E' E₁' k hk o o₁ h h₁ q o' hScInProof_31 f => ?_,
    fun M m c y y' z z' u v h h' q s => ?_⟩
  · obtain ⟨_, u, h⟩ := G.ex (C.wf _ _ _ _ m).1
    obtain ⟨v, s, t⟩ := h.split G'.isNonarchimedeanFactorial m
    exact ⟨_, mulMemExistsSingle s.1 h.1, t⟩
  · obtain ⟨z, a, r⟩ := G.ex h.X.1
    obtain ⟨z₁, a₁, r₁⟩ := G.ex h₁.X.1
    obtain ⟨δ, hk', rfl, q'⟩ := matrixIdentity_493 h3 fn hk r r₁
    obtain ⟨F, s⟩ := G.on m o r
    obtain ⟨F₁, s₁⟩ := G.on m' o₁ r₁
    obtain ⟨b, t, rfl⟩ := sp r h
    obtain ⟨b₁, t₁, rfl⟩ := sp r₁ h₁
    exact G'.sg c m c' m' d δ β _ _ z y' b b₁ F F₁ E' E₁' _ hk' s s₁ t t₁ (aEqB_35 h3 r.1.1 (by
      rw [mul_assoc, q, mul_assoc, mul_assoc, q'])) o' hScInProof_31 (G.sg c m c' m' d α δ x x₁ y z a a₁ E E₁ F F₁ k hk o o₁ r r₁ q' s s₁ f)
  obtain ⟨z₁, b, r'⟩ := G.ex h'.X.1
  obtain ⟨y₁, a, r, j⟩ := G.natDegreeNeEval h3 m c r' h.X.1
  obtain ⟨u, t, rfl⟩ := sp r h
  obtain ⟨v, t', rfl⟩ := sp r' h'
  refine G'.sp M m c _ _ _ _ u v t t' ?_ (G.sp M m c _ _ _ _ a b r r' j s)
  simpa only [mul_assoc, mulEqOne_4 h3 r'.1.1, mul_one] using
    expSym_7 (iffSubZeroCastOne.1 r'.1.2.2) (expSym_2 (isSymmInProof (mulSubZeroLeOne (fun _ => existsSingleNormNonneg t.1) j)) q)
theorem powEqAlgebraMap (isNonarchimedeanFactorial : ∀ y y' w, C.SrcTgtCoreConditionToRData e.v.σ y y' w → ∃ u ∈ existsSingle D p 3, subfieldInProof_3 w u) :
    (∃ τ', TwoFamGenSymData e e.v.σ τ') ∧ ∀ f : ℕ, ∃ τ', TwoFamGenSymData e (e.v.σ ^ f) τ' := by
  have nu := fun a => (e.v.fr a).1
  have G : TwoFamGenSymData e e.v.σ ((e.v.σ.toRingHom.comp e.w.V.subtype).codRestrict e.w.V fun a =>
      (e.valuationLePow_2 _).2 ((nu _).trans_le ((e.valuationLePow_2 _).1 a.2))) :=
    fixMatrixIdentity h3 fn (.inl fun x m => e.toLoc.valuationStrictBound_2.2 ((e.v.fr x).2 ((e.valuationLePow_2 x).1 m))) (fun _ => rfl) nu isNonarchimedeanFactorial
  refine ⟨⟨_, G⟩, fun f => ?_⟩
  induction f with
  | zero =>
    rw [pow_zero]
    refine ⟨.id _, fixMatrixIdentity (τ := .refl ℂ) h3 fn (.inr fun x _ => by simp) (fun _ => rfl) (fun _ => rfl) fun y y' w m => ?_⟩
    obtain ⟨γ, g, -, t⟩ := (C.one y (C.wf _ _ _ _ m).1 y' w).1 m
    exact ⟨_, kMemExistsSingle h3 (matrixMembership_2 g), fun M m _ => matrixInProof_338 (t M m)⟩
  | succ f ih =>
    rw [pow_succ']
    exact ih.elim fun _ G' => ⟨_, G'.comp h3 fn G⟩

end PureShimura.PadicFrobenius.A
