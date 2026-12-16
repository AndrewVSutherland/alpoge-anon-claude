module
public import P.ThetaNullHeights.SiegelMatrices.LeftEqAddAddPowChar

@[expose] public section

namespace Arithmetic.AbelianHeights.PDerivationLifts

structure BaseRedAlgebraMapOnFunData (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] where
  base : B →+* R
  red : S →+* K
  polynomialIdentityEqAlgebraMap_2 : ∀ b, red (algebraMap B S b) = algebraMap R K (base b)
  injective : Function.Injective (algebraMap R K)
  hAdjoinEqTop : Algebra.adjoin R (Set.range red) = ⊤
  lt : n < n'
  liftedAlgebraHsurj : ι → Subalgebra B S
  chartImpl : ι → Subalgebra R K
  overlap : ι → ι → Subalgebra R K
  pole : ι → K
  origin : ι
  oMembership_2 : ∀ c, pole c ∈ chartImpl c
  hPoleEqOne : pole origin = 1
  hRedMemGrade : ∀ c, ∀ v ∈ liftedAlgebraHsurj c, red v ∈ chartImpl c
  hChartLeOverlap : ∀ c c', chartImpl c ≤ overlap c c'
  hChartLeOverlap_2 : ∀ c c', chartImpl c' ≤ overlap c c'
  exists_unit : ∀ c v, ∃ τ ∈ liftedAlgebraHsurj c, IsUnit τ ∧ τ * v ∈ liftedAlgebraHsurj c
  hMulMembership : ∀ c c', ∀ v ∈ liftedAlgebraHsurj c, ∃ τ ∈ liftedAlgebraHsurj c', τ * v ∈ liftedAlgebraHsurj c' ∧
    ∃ θ ∈ overlap c c', θ * red τ = 1
  smooth : ∀ c, Algebra.FormallySmooth B (liftedAlgebraHsurj c)
  derivationInProof_7 : Fin g → Derivation B S S
  field : Fin g → Derivation R K K
  hFieldEqRed : ∀ a v, field a (red v) = red (derivationInProof_7 a v)
  hChartMembership_2 : ∀ a c, ∀ z ∈ chartImpl c, field a z ∈ chartImpl c
  coframe : Fin g → Ω[S⁄B]
  expand : ∀ v, KaehlerDifferential.D B S v = ∑ a, derivationInProof_7 a v • coframe a
  dual : ∀ c a, ∃ (m : ℕ) (u v : Fin m → S), (∀ i, u i ∈ liftedAlgebraHsurj c ∧ v i ∈ liftedAlgebraHsurj c) ∧
    ∀ b, ∑ i, u i * derivationInProof_7 b (v i) = if a = b then 1 else 0
  cech : ∀ h : ι → K, (∀ c c', h c - h c' ∈ overlap c c') →
    ∃ z : K, ∀ c, pole c ^ n * (h c - z) ∈ chartImpl c

namespace BaseRedAlgebraMapOnFunData

variable {g n n' : ℕ} {ι B S R K B' S' R' K' : Type} [CommRing B] [CommRing S] [CommRing R]
  [CommRing K] [Algebra B S] [Algebra R K] [CommRing B'] [CommRing S'] [CommRing R']
  [CommRing K'] [Algebra B' S'] [Algebra R' K']

def specialisesLeLogHeight (𝒟 : BaseRedAlgebraMapOnFunData g n n' ι B S R K) (m : ℕ) : Submodule R K where
  carrier := {z | ∀ c, 𝒟.pole c ^ m * z ∈ 𝒟.chartImpl c}
  add_mem' ha hb c := by rw [mul_add]; exact add_mem (ha c) (hb c)
  zero_mem' c := by rw [mul_zero]; exact zero_mem _
  smul_mem' r z hz c := by rw [mul_smul_comm]; exact (𝒟.chartImpl c).smul_mem (hz c) r

def formsImpl (𝒟 : BaseRedAlgebraMapOnFunData g n n' ι B S R K) : Submodule R (Fin g → K) :=
  Submodule.pi Set.univ fun _ => 𝒟.specialisesLeLogHeight n'

theorem poleMemChart (𝒟 : BaseRedAlgebraMapOnFunData g n n' ι B S R K) (a : Fin g) (c : ι) {z : K}
    (hz : 𝒟.pole c ^ n * z ∈ 𝒟.chartImpl c) : 𝒟.pole c ^ n' * 𝒟.field a z ∈ 𝒟.chartImpl c := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt 𝒟.lt
  have key : 𝒟.pole c ^ n' * 𝒟.field a z = 𝒟.pole c ^ j * (𝒟.pole c * 𝒟.field a (𝒟.pole c ^ n * z)
      - n * (𝒟.pole c ^ n * z) * 𝒟.field a (𝒟.pole c)) := by
    subst hj
    rcases n with _ | n <;> simp [Derivation.leibniz_pow] <;> ring
  rw [key]
  exact mul_mem (pow_mem (𝒟.oMembership_2 c) j) (sub_mem
    (mul_mem (𝒟.oMembership_2 c) (𝒟.hChartMembership_2 a c _ hz))
    (mul_mem (mul_mem (natCast_mem _ n) hz) (𝒟.hChartMembership_2 a c _ (𝒟.oMembership_2 c))))

def formsInProof (𝒟 : BaseRedAlgebraMapOnFunData g n n' ι B S R K) : 𝒟.specialisesLeLogHeight n →ₗ[R] 𝒟.formsImpl where
  toFun z := ⟨fun a => 𝒟.field a z, fun a _ c => 𝒟.poleMemChart a c (z.2 c)⟩
  map_add' z w := by ext a; simp
  map_smul' r z := by ext a; simp

structure RedAlgebraMapMapAlgebraMapOnFunData (p : ℕ) (𝒟 : BaseRedAlgebraMapOnFunData g n n' ι B S R K) (ε : R) (δ : B → R) (δ' : S → K) :
    Prop where
  redAlgebraMap : MapAddDepMapMulLeftEqAddData p 𝒟.red (algebraMap R K ε) δ'
  map_algebraMap : ∀ b, δ' (algebraMap B S b) = algebraMap R K (δ b)
  hPoleMembership : ∀ c, ∀ v ∈ 𝒟.liftedAlgebraHsurj c, 𝒟.pole c ^ n * δ' v ∈ 𝒟.chartImpl c

def AlgebraMapRedCondition (p : ℕ) (𝒟 : BaseRedAlgebraMapOnFunData g n n' ι B S R K) (ε : R) (δ : B → R) (ϖ : Fin g → 𝒟.formsImpl) :
    Prop :=
  ∃ δ' : S → K, 𝒟.RedAlgebraMapMapAlgebraMapOnFunData p ε δ δ' ∧ ∀ v b,
    algebraMap R K ε * 𝒟.red v ^ (p - 1) * 𝒟.field b (𝒟.red v) + 𝒟.field b (δ' v) =
      ∑ a, 𝒟.field a (𝒟.red v) ^ p * (ϖ a : Fin g → K) b

structure OnFunMatrixMatrixOnFunData (𝒟 : BaseRedAlgebraMapOnFunData g n n' ι B S R K) (onBaseInProof : BaseRedAlgebraMapOnFunData g n n' ι B' S' R' K') where
  mvPolynomialInProof_36 : R →+* R'
  onFun : K →+* K'
  matrix : Matrix (Fin g) (Fin g) R'
  hOnFunEqAlgebraMap : ∀ r, onFun (algebraMap R K r) = algebraMap R' K' (mvPolynomialInProof_36 r)
  hChartMembership_3 : ∀ c, ∀ z ∈ 𝒟.chartImpl c, onFun z ∈ onBaseInProof.chartImpl c
  hOnFunEqPole : ∀ c, onFun (𝒟.pole c) = onBaseInProof.pole c
  hFieldEqMatrix : ∀ b z, onBaseInProof.field b (onFun z) = ∑ a, matrix b a • onFun (𝒟.field a z)

structure OnBaseAlgebraMapRedOnFunData (𝒟 : BaseRedAlgebraMapOnFunData g n n' ι B S R K) (onBaseInProof : BaseRedAlgebraMapOnFunData g n n' ι B' S' R' K')
    extends 𝒟.OnFunMatrixMatrixOnFunData onBaseInProof where
  onBase : B →+* B'
  hMap_67 : S →+* S'
  hAlgebraMapIdentity_5 : ∀ b, hMap_67 (algebraMap B S b) = algebraMap B' S' (onBase b)
  hRedEqOnFun : ∀ v, onBaseInProof.red (hMap_67 v) = onFun (𝒟.red v)
  hMem_8 : ∀ c, ∀ v ∈ 𝒟.liftedAlgebraHsurj c, hMap_67 v ∈ onBaseInProof.liftedAlgebraHsurj c

def OnFunMatrixMatrixOnFunData.reflImpl (𝒟 : BaseRedAlgebraMapOnFunData g n n' ι B S R K) : 𝒟.OnFunMatrixMatrixOnFunData 𝒟 where
  mvPolynomialInProof_36 := .id _
  onFun := .id _
  matrix := 1
  hOnFunEqAlgebraMap _ := rfl
  hChartMembership_3 _ _ h := h
  hOnFunEqPole _ := rfl
  hFieldEqMatrix b z := by simp [Matrix.one_apply]

structure DegreeAlgebraMapMemAlgebraMapOnFun (𝒟 : BaseRedAlgebraMapOnFunData g n n' ι B S R K) where
  integerInProof_6 : ℤ → Set B
  degree : ℤ → Set S
  algebraMap_mem : ∀ d, ∀ b ∈ integerInProof_6 d, algebraMap B S b ∈ degree d
  hAddSubgroupEqTop_2 : AddSubgroup.closure (⋃ d, integerInProof_6 d) = ⊤
  hAddSubgroupEqTop : AddSubgroup.closure (⋃ d, degree d) = ⊤
  hMem_10 : ∀ c, ∀ v ∈ 𝒟.liftedAlgebraHsurj c,
    v ∈ AddSubgroup.closure ((⋃ d, degree d) ∩ 𝒟.liftedAlgebraHsurj c)
  twist : ∀ (V : Type) [CommRing V] (ξ : S →+* V) (τ : Vˣ),
    ∃ finiteIndexInProof : S →+* V, ∀ d, ∀ v ∈ degree d, finiteIndexInProof v = (τ ^ d : Vˣ) * ξ v

variable {𝒟 : BaseRedAlgebraMapOnFunData g n n' ι B S R K} {onBaseInProof : BaseRedAlgebraMapOnFunData g n n' ι B' S' R' K'}

theorem OnFunMatrixMatrixOnFunData.onFunMembership (φ : 𝒟.OnFunMatrixMatrixOnFunData onBaseInProof) {m : ℕ} {z : K}
    (hz : z ∈ 𝒟.specialisesLeLogHeight m) : φ.onFun z ∈ onBaseInProof.specialisesLeLogHeight m := fun c => by
  rw [← φ.hOnFunEqPole, ← map_pow, ← map_mul]; exact φ.hChartMembership_3 c _ (hz c)

def OnFunMatrixMatrixOnFunData.push (φ : 𝒟.OnFunMatrixMatrixOnFunData onBaseInProof) (ω : 𝒟.formsImpl) : onBaseInProof.formsImpl :=
  ⟨fun b => ∑ a, φ.matrix b a • φ.onFun ((ω : Fin g → K) a), fun _ _ =>
    Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (φ.onFunMembership (ω.2 a trivial))⟩

@[simp] theorem OnFunMatrixMatrixOnFunData.reflIdentity (ω : 𝒟.formsImpl) : (OnFunMatrixMatrixOnFunData.reflImpl 𝒟).push ω = ω := by
  ext b; simp [OnFunMatrixMatrixOnFunData.push, OnFunMatrixMatrixOnFunData.reflImpl, Matrix.one_apply]

theorem OnFunMatrixMatrixOnFunData.pushEqForms (φ : 𝒟.OnFunMatrixMatrixOnFunData onBaseInProof) (z : 𝒟.specialisesLeLogHeight n) :
    φ.push (𝒟.formsInProof z) = onBaseInProof.formsInProof ⟨φ.onFun z, φ.onFunMembership z.2⟩ := by
  ext b; exact (φ.hFieldEqMatrix b z).symm

def OnFunMatrixMatrixOnFunData.AlgebraMapRedCondition (p : ℕ) (φ : 𝒟.OnFunMatrixMatrixOnFunData onBaseInProof) (ε' : R') (δ' : B → R')
    (formsInProof_11 : Fin g → onBaseInProof.formsImpl) : Prop :=
  ∃ η : S → K', MapAddDepMapMulLeftEqAddData p (φ.onFun.comp 𝒟.red) (algebraMap R' K' ε') η ∧
    (∀ b, η (algebraMap B S b) = algebraMap R' K' (δ' b)) ∧
    (∀ c, ∀ v ∈ 𝒟.liftedAlgebraHsurj c, onBaseInProof.pole c ^ n * η v ∈ onBaseInProof.chartImpl c) ∧
    ∀ v b, algebraMap R' K' ε' * φ.onFun (𝒟.red v) ^ (p - 1) * onBaseInProof.field b (φ.onFun (𝒟.red v)) +
      onBaseInProof.field b (η v) = ∑ a, onBaseInProof.field a (φ.onFun (𝒟.red v)) ^ p * (formsInProof_11 a : Fin g → K') b

theorem AlgebraMapRedCondition.reflImpl {p : ℕ} {ε : R} {δ : B → R} {ϖ : Fin g → 𝒟.formsImpl}
    (h : 𝒟.AlgebraMapRedCondition p ε δ ϖ) : (OnFunMatrixMatrixOnFunData.reflImpl 𝒟).AlgebraMapRedCondition p ε δ ϖ :=
  let ⟨η, hη, e⟩ := h
  ⟨η, hη.redAlgebraMap, hη.map_algebraMap, hη.hPoleMembership, e⟩

theorem AlgebraMapRedCondition.comapSubmodule {p : ℕ} {ε' : R'} {δ' : B' → R'} {formsInProof_11 : Fin g → onBaseInProof.formsImpl}
    (h : onBaseInProof.AlgebraMapRedCondition p ε' δ' formsInProof_11) (φ : 𝒟.OnBaseAlgebraMapRedOnFunData onBaseInProof) :
    φ.toOnFunMatrixMatrixOnFunData.AlgebraMapRedCondition p ε' (fun b => δ' (φ.onBase b)) formsInProof_11 := by
  obtain ⟨η, hη, e⟩ := h
  refine ⟨fun v => η (φ.hMap_67 v), ?_, fun b => ?_,
    fun c v hvImpl => hη.hPoleMembership c _ (φ.hMem_8 c v hvImpl), fun v b => ?_⟩
  · have := hη.redAlgebraMap.comp φ.hMap_67
    rwa [show onBaseInProof.red.comp φ.hMap_67 = φ.onFun.comp 𝒟.red from RingHom.ext φ.hRedEqOnFun] at this
  · simp only [φ.hAlgebraMapIdentity_5, hη.map_algebraMap]
  · simpa only [φ.hRedEqOnFun] using e (φ.hMap_67 v) b

theorem OnBaseAlgebraMapRedOnFunData.baseIdentity_2 (φ : 𝒟.OnBaseAlgebraMapRedOnFunData onBaseInProof) (b : B) :
    onBaseInProof.base (φ.onBase b) = φ.mvPolynomialInProof_36 (𝒟.base b) :=
  onBaseInProof.injective <| by
    rw [← onBaseInProof.polynomialIdentityEqAlgebraMap_2, ← φ.hAlgebraMapIdentity_5, φ.hRedEqOnFun, 𝒟.polynomialIdentityEqAlgebraMap_2,
      φ.hOnFunEqAlgebraMap]

structure FuncFormFormsOnFunData (𝒟 : BaseRedAlgebraMapOnFunData g n n' ι B S R K) (J L : Type) where
  func : J → 𝒟.specialisesLeLogHeight n
  form : L → 𝒟.formsImpl →ₗ[R] R

namespace FuncFormFormsOnFunData

variable {J L σ A : Type} [CommRing A] {r : ℕ} (μ : 𝒟.FuncFormFormsOnFunData J L)

def finrankEqLogHeight (y : R →+* A) (ω : 𝒟.formsImpl) : L → A := fun l => y (μ.form l ω)

def matrixInProof_156 (y : R →+* A) (β : Fin r → J) (γ : Fin g ⊕ Fin r → L) (u : Fin g → L → A) : A :=
  (Matrix.of fun i j : Fin g ⊕ Fin r =>
    Sum.elim u (fun b => μ.finrankEqLogHeight y (𝒟.formsInProof (μ.func (β b)))) j (γ i)).det

noncomputable def polynomial [Fintype σ] (β : Fin r → J) (γ : Fin g ⊕ Fin r → L)
    (frameDim : Fin g → 𝒟.formsImpl) (ϖ : σ → Fin g → 𝒟.formsImpl) : MvPolynomial σ R :=
  μ.matrixInProof_156 MvPolynomial.C β γ fun a => μ.finrankEqLogHeight MvPolynomial.C (frameDim a) +
    ∑ s, (MvPolynomial.X s : MvPolynomial σ R) • μ.finrankEqLogHeight MvPolynomial.C (ϖ s a)

def ArithmeticCondition [Fintype L] : Prop := ∃ ω : L → 𝒟.formsImpl, ∀ η, η = ∑ l, μ.form l η • ω l

def OnFunFuncCondition (μ' : onBaseInProof.FuncFormFormsOnFunData J L) (φ : 𝒟.OnFunMatrixMatrixOnFunData onBaseInProof) (u v : R') : Prop :=
  (∀ j, φ.onFun (μ.func j) = u • (μ'.func j : K')) ∧
    ∀ l ω, φ.mvPolynomialInProof_36 (μ.form l ω) = v * μ'.form l (φ.push ω)

theorem matrixIdentity_1324 {A' : Type} [CommRing A'] (ψ : A →+* A') (y : R →+* A) (β : Fin r → J)
    (γ : Fin g ⊕ Fin r → L) (u : Fin g → L → A) :
    ψ (μ.matrixInProof_156 y β γ u) = μ.matrixInProof_156 (ψ.comp y) β γ fun a l => ψ (u a l) := by
  rw [matrixInProof_156, RingHom.map_det]
  congr 1
  ext i j
  cases j <;> rfl

theorem mvPolynomialEqMatrix [Fintype σ] (y : R →+* A) (t : σ → A) (β : Fin r → J)
    (γ : Fin g ⊕ Fin r → L) (frameDim : Fin g → 𝒟.formsImpl) (ϖ : σ → Fin g → 𝒟.formsImpl) :
    MvPolynomial.eval₂ y t (μ.polynomial β γ frameDim ϖ) =
      μ.matrixInProof_156 y β γ fun a => μ.finrankEqLogHeight y (frameDim a) + ∑ s, t s • μ.finrankEqLogHeight y (ϖ s a) := by
  rw [← MvPolynomial.coe_eval₂Hom, polynomial, matrixIdentity_1324, MvPolynomial.eval₂Hom_comp_C]
  congr 1
  ext a l
  simp [finrankEqLogHeight]

end FuncFormFormsOnFunData

end BaseRedAlgebraMapOnFunData

structure PartDerivationExpandOnFunData (O : Type) {B σ : Type} [CommRing O] [CommRing B] [Algebra O B] [Fintype σ]
    [DecidableEq σ] (f : σ → B) (W : B) where
  part : σ → Derivation O B B
  hPartIdentity : ∀ i j, part i (f j) = if i = j then W else 0
  expand : ∀ b, W • KaehlerDifferential.D O B b = ∑ i, part i b • KaehlerDifferential.D O B (f i)

namespace PartDerivationExpandOnFunData

variable {O B R σ : Type} [CommRing O] [CommRing B] [CommRing R] [Algebra O B] [Fintype σ]
  [DecidableEq σ] {f : σ → B} {W : B}

def partInProof (p : ℕ) (F : PartDerivationExpandOnFunData O f W) (π : B →+* R) (i : σ) (b : B) : R := π (F.part i b) ^ p

def partInProof_2 (p : ℕ) (F : PartDerivationExpandOnFunData O f W) (π : B →+* R) (δ : B → R) (b : B) : R :=
  π W ^ p * δ b - ∑ i, δ (f i) * F.partInProof p π i b

end PartDerivationExpandOnFunData

def BaseRedAlgebraMapOnFunData.BasePartCondition (p : ℕ) {g n n' : ℕ} {ι B S R K σ : Type} [CommRing B] [CommRing S]
    [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [Fintype σ] [DecidableEq σ]
    (𝒟 : BaseRedAlgebraMapOnFunData g n n' ι B S R K) {f : σ → B} {W : B} (F : PartDerivationExpandOnFunData ℤ f W) (δ : B → R)
    (frameDim : Fin g → 𝒟.formsImpl) (ϖ : σ → Fin g → 𝒟.formsImpl) : Prop :=
  𝒟.AlgebraMapRedCondition p (𝒟.base W ^ p) (F.partInProof_2 p 𝒟.base δ) frameDim ∧
    ∀ i, 𝒟.AlgebraMapRedCondition p 0 (F.partInProof p 𝒟.base i) (ϖ i)

end Arithmetic.AbelianHeights.PDerivationLifts
