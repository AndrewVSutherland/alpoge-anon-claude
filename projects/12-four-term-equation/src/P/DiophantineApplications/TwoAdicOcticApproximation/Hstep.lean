import P.DiophantineApplications.TwoAdicResidueFields.ZeroTwo

namespace Arithmetic.TwoAdicEighthPowers
open Arithmetic.FourTermSeventhPowers

namespace submoduleCompletion
variable {κ : Type} [Field κ] {G : submoduleCompletion κ} {t S x : κ} {k : ℕ}

theorem maxIdentity_22 (a : Γ) : max 1 (a ^ 2) = max 1 a ^ 2 := by
  rcases le_total a 1 with h | h
  · rw [max_eq_left h, max_eq_left (pow_le_one' h 2), one_pow]
  · rw [max_eq_right h, max_eq_right (one_le_pow_of_one_le' h 2)]

theorem mulIff_59 (hS : S ^ 2 = t) : G.H t k x ↔ G.H S (2 * k) x := by
  have e : ∀ d, max 1 (G.v d t) ^ k = max 1 (G.v d S) ^ (2 * k) := fun d => by
    rw [← hS, map_pow, maxIdentity_22, pow_mul]
  exact ⟨fun h d => by rw [← e d]; exact h d, fun h d => by rw [e d]; exact h d⟩

theorem sNotMem_4 (ht : t ∉ G.C) (hS : S ^ 2 = t) : S ∉ G.C := fun h => ht (by rw [← hS]; exact G.C.pow_mem h 2)

theorem powIdentity_1192 (ht : t ∉ G.C) (hS : S ^ 2 = t) {g α β : κ} (hα : G.H t 1 α) (hβ : G.H t 1 β)
    (e : g ^ 2 = t ^ 3 * α + β) :
    ∃ ν ν', G.H S 1 ν ∧ G.H S 1 ν' ∧ α = ν ^ 2 ∧ β = ν' ^ 2 ∧ g = S ^ 3 * ν + ν' :=
  split (sNotMem_4 ht hS) ((mulIff_59 hS).1 hα) ((mulIff_59 hS).1 hβ) (by rw [e, ← hS]; ring)

theorem reprIff (ht : t ∉ G.C) (hS : S ^ 2 = t) {q m y y' : κ} (hq : G.H t 2 q) (hm : m ∈ G.C)
    (hy : G.H t 3 y) (hy' : G.H t 3 y') (e : (q + m * t) ^ 4 * t = t ^ 7 * y + y') :
    ∃ ν ν', G.H S 1 ν ∧ G.H S 1 ν' ∧ q = m * t + S ^ 3 * ν + ν' := by
  have hg : G.H t 2 (q + m * t) := (hq.add ((H.comapIdentity hm).mul H.sumIffAeval)).mono (by norm_num)
  obtain ⟨α, β, hα, hβ, -, -, e1⟩ := l2Impl ht hg hy hy' e
  obtain ⟨ν, ν', h1, h2, -, -, e2⟩ := powIdentity_1192 ht hS hα hβ e1
  exact ⟨ν, ν', h1, h2, by linear_combination e2 - m * t * G.two⟩

theorem hstepImpl (hS : S ^ 2 = t) {q₁ q₂ m1 prodEqMul a1 b1Impl a2 b2Impl MatrixIffCondition Y epsilonEpsilonSpec : κ} (h1 : G.H S 1 a1) (h1Impl : G.H S 1 b1Impl)
    (h2 : G.H S 1 a2) (h2' : G.H S 1 b2Impl) (c1 : m1 ∈ G.C) (c2 : prodEqMul ∈ G.C) (continuousGtFderiv : MatrixIffCondition ∈ G.C)
    (hY : G.H t 3 Y) (hY' : G.H t 3 epsilonEpsilonSpec)
    (e1 : q₁ = m1 * S ^ 2 + S ^ 3 * a1 + b1Impl) (e2 : q₂ = prodEqMul * S ^ 2 + S ^ 3 * a2 + b2Impl)
    (e : t * (MatrixIffCondition * t ^ 4 + t ^ 2 * q₁ + t ^ 4 * q₂ + t ^ 4 * q₁ ^ 2 + q₂ ^ 2) = t ^ 7 * Y + epsilonEpsilonSpec) :
    ∃ n1 ∈ G.C, ∃ n2Impl ∈ G.C, MatrixIffCondition * S ^ 4 + m1 * S ^ 2 + S ^ 3 * a1 + b1Impl + prodEqMul * S ^ 6 + S ^ 7 * a2 + S ^ 4 * b2Impl +
      S ^ 4 * b1Impl ^ 2 + S ^ 2 * a2 ^ 2 = n1 * S ^ 8 + n2Impl := by
  have mvPolynomialInl_2 : G.H S 6 Y := (mulIff_59 hS).1 hY
  have hMulIffIdentity : G.H S 6 epsilonEpsilonSpec := (mulIff_59 hS).1 hY'
  subst hS e1 e2
  obtain ⟨P, hP⟩ : ∃ P, P = MatrixIffCondition * S ^ 4 + m1 * S ^ 2 + S ^ 3 * a1 + b1Impl + prodEqMul * S ^ 6 + S ^ 7 * a2 + S ^ 4 * b2Impl +
      S ^ 4 * b1Impl ^ 2 + S ^ 2 * a2 ^ 2 := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = Y + m1 ^ 2 + S ^ 2 * a1 ^ 2 := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = epsilonEpsilonSpec + prodEqMul ^ 2 * S ^ 6 + S ^ 2 * b2Impl ^ 2 := ⟨_, rfl⟩
  have constInProof_2 : G.H S 8 P := by rw [hP]; hh
  have hMemOfMemNhdsWithinIdentity : G.H S 6 U := by rw [hU]; hh
  have gVImpl : G.H S 6 V := by rw [hV]; hh
  have key : S ^ 14 * U = S ^ 6 * P + V := by
    rw [hU, hV, hP]
    linear_combination -e + (S ^ 16 * a1 ^ 2 + S ^ 15 * a1 * m1 + S ^ 14 * m1 ^ 2 + S ^ 13 * a1 * b1Impl + S ^ 12 * b1Impl * m1 + S ^ 7 * a2 * prodEqMul + S ^ 5 * a2 * b2Impl + S ^ 4 * b2Impl * prodEqMul - epsilonEpsilonSpec) * G.two
  have hn1 : U ∈ G.C := (equivEqZero (n := 14) (j := 0) (topInProof_8 14) hMemOfMemNhdsWithinIdentity (by hh) key.symm).toC
  have eVImpl : V = S ^ 6 * (P + S ^ 8 * U) := by linear_combination -key - S ^ 6 * P * G.two
  have matrixGeneralLinearGroup_3 : G.H S 8 (P + S ^ 8 * U) := (constInProof_2.add ((H.sumIffAeval.pow 8).mul (H.comapIdentity hn1))).mono (by norm_num)
  have hn2 : P + S ^ 8 * U ∈ G.C := (equivEqZero (n := 6) (j := 0) (topInProof_8 6) matrixGeneralLinearGroup_3 gVImpl eVImpl).toC
  exact ⟨U, hn1, P + S ^ 8 * U, hn2, by rw [← hP]; linear_combination -(U * S ^ 8) * G.two⟩

theorem cardIffValuationIdentity (ht : S ∉ G.C) {m1 prodEqMul a1 b1Impl a2 b2Impl MatrixIffCondition n1 n2Impl : κ} (h1 : G.H S 1 a1) (h1Impl : G.H S 1 b1Impl)
    (h2 : G.H S 1 a2) (h2' : G.H S 1 b2Impl) (c1 : m1 ∈ G.C) (c2 : prodEqMul ∈ G.C) (continuousGtFderiv : MatrixIffCondition ∈ G.C)
    (d1 : n1 ∈ G.C) (d2 : n2Impl ∈ G.C)
    (e : MatrixIffCondition * S ^ 4 + m1 * S ^ 2 + S ^ 3 * a1 + b1Impl + prodEqMul * S ^ 6 + S ^ 7 * a2 + S ^ 4 * b2Impl +
      S ^ 4 * b1Impl ^ 2 + S ^ 2 * a2 ^ 2 = n1 * S ^ 8 + n2Impl) :
    b1Impl = n2Impl ∧ a2 = n1 * S ∧ m1 = 0 ∧ prodEqMul = 0 ∧ ∃ j ∈ G.C, a1 = j * S ∧ b2Impl = j + MatrixIffCondition + n1 ^ 2 + n2Impl ^ 2 := by
  have two := G.two
  obtain ⟨R, hR⟩ : ∃ R, R = MatrixIffCondition * S ^ 2 + m1 + S * a1 + prodEqMul * S ^ 4 + S ^ 5 * a2 + S ^ 2 * b2Impl + S ^ 2 * b1Impl ^ 2 +
      a2 ^ 2 + n1 * S ^ 6 := ⟨_, rfl⟩
  have matrixGeneralLinearGroup_2 : G.H S 6 R := by rw [hR]; hh
  have eRImpl : b1Impl + n2Impl = S ^ 2 * R := by rw [hR]; linear_combination -e + (b1Impl - n1 * S ^ 8) * two
  have gb : G.H S 1 (b1Impl + n2Impl) := by hh
  have intermediateFieldFrame := aevalIff ht (topInProof_8 2) matrixGeneralLinearGroup_2 gb eRImpl (by norm_num)
  have hb1 : b1Impl = n2Impl := by linear_combination eRImpl + S ^ 2 * intermediateFieldFrame - n2Impl * two
  have toFunInvFun_2 : MatrixIffCondition * S ^ 2 + m1 + S * a1 + prodEqMul * S ^ 4 + S ^ 5 * a2 + S ^ 2 * b2Impl + S ^ 2 * n2Impl ^ 2 + a2 ^ 2 +
      n1 * S ^ 6 = 0 := by rw [← hb1, ← hR]; exact intermediateFieldFrame
  obtain ⟨g, hg⟩ : ∃ g, g = a2 + n1 * S := ⟨_, rfl⟩
  have hFacts_3 : G.H S 1 g := by rw [hg]; hh
  have e2 : MatrixIffCondition * S ^ 2 + m1 + S * a1 + prodEqMul * S ^ 4 + S ^ 2 * b2Impl + S ^ 2 * n2Impl ^ 2 + g ^ 2 + n1 ^ 2 * S ^ 2 =
      S ^ 5 * g := by
    rw [hg]; linear_combination toFunInvFun_2 + (a2 * n1 * S + n1 ^ 2 * S ^ 2 - S ^ 5 * a2 - n1 * S ^ 6) * two
  have hTwo : G.H S 4 (MatrixIffCondition * S ^ 2 + m1 + S * a1 + prodEqMul * S ^ 4 + S ^ 2 * b2Impl + S ^ 2 * n2Impl ^ 2 + g ^ 2 +
      n1 ^ 2 * S ^ 2) := by hh
  have g0Impl := aevalIff ht (topInProof_8 5) hFacts_3 hTwo e2 (by norm_num)
  have ha2Impl : a2 = n1 * S := by linear_combination -hg + g0Impl - n1 * S * two
  have evalElimGt : MatrixIffCondition * S ^ 2 + m1 + S * a1 + prodEqMul * S ^ 4 + S ^ 2 * b2Impl + S ^ 2 * n2Impl ^ 2 + n1 ^ 2 * S ^ 2 = 0 := by
    linear_combination e2 + (S ^ 5 - g) * g0Impl
  obtain ⟨X, hX⟩ : ∃ X, X = a1 + prodEqMul * S ^ 3 + S * (MatrixIffCondition + b2Impl + n2Impl ^ 2 + n1 ^ 2) := ⟨_, rfl⟩
  have mvPolynomialInl : G.H S 4 X := by rw [hX]; hh
  have e3Impl : m1 = S * X := by
    rw [hX]; linear_combination evalElimGt - (S * a1 + prodEqMul * S ^ 4 + S ^ 2 * (MatrixIffCondition + b2Impl + n2Impl ^ 2 + n1 ^ 2)) * two
  obtain ⟨hm1, xNeZeroIsHomogeneousXNotMem⟩ := zero' ht c1 mvPolynomialInl e3Impl
  obtain ⟨Z, hZIdentity⟩ : ∃ Z, Z = prodEqMul * S ^ 2 + MatrixIffCondition + b2Impl + n2Impl ^ 2 + n1 ^ 2 := ⟨_, rfl⟩
  have dualNumberModel_2 : G.H S 2 Z := by rw [hZIdentity]; hh
  have eZ : a1 = S ^ 1 * Z := by
    rw [hZIdentity]; linear_combination xNeZeroIsHomogeneousXNotMem - hX - (prodEqMul * S ^ 3 + S * (MatrixIffCondition + b2Impl + n2Impl ^ 2 + n1 ^ 2)) * two
  have hZImpl : Z ∈ G.C := (equivEqZero (n := 1) (j := 0) (topInProof_8 1) dualNumberModel_2 h1 eZ).toC
  have eW : Z + MatrixIffCondition + b2Impl + n2Impl ^ 2 + n1 ^ 2 = S ^ 2 * prodEqMul := by
    linear_combination hZIdentity + (MatrixIffCondition + b2Impl + n2Impl ^ 2 + n1 ^ 2) * two
  have subalgebraEqTop : G.H S 1 (Z + MatrixIffCondition + b2Impl + n2Impl ^ 2 + n1 ^ 2) :=
    ((((H.comapIdentity hZImpl).add (H.comapIdentity continuousGtFderiv)).add h2').add ((H.comapIdentity d2).pow 2) |>.add ((H.comapIdentity d1).pow 2)).mono (by norm_num)
  have hm2Impl := aevalIff ht (topInProof_8 2) (H.comapIdentity c2) subalgebraEqTop eW (by norm_num)
  exact ⟨hb1, ha2Impl, hm1, hm2Impl, Z, hZImpl, by linear_combination eZ,
    by linear_combination -hZIdentity - S ^ 2 * hm2Impl - (MatrixIffCondition + n1 ^ 2 + n2Impl ^ 2) * two⟩

theorem powIdentity_232 (ht : t ∉ G.C) (hS : S ^ 2 = t) {q₁ q₂ m1 prodEqMul MatrixIffCondition y₁ famZMod_33 y₂ y₂' Y epsilonEpsilonSpec : κ}
    (hq₁ : G.H t 2 q₁) (hq₂ : G.H t 2 q₂) (c1 : m1 ∈ G.C) (c2 : prodEqMul ∈ G.C) (continuousGtFderiv : MatrixIffCondition ∈ G.C)
    (g₁ : G.H t 3 y₁) (g₁' : G.H t 3 famZMod_33) (g₂ : G.H t 3 y₂) (g₂' : G.H t 3 y₂') (hY : G.H t 3 Y) (hY' : G.H t 3 epsilonEpsilonSpec)
    (b₁ : (q₁ + m1 * t) ^ 4 * t = t ^ 7 * y₁ + famZMod_33) (b₂ : (q₂ + prodEqMul * t) ^ 4 * t = t ^ 7 * y₂ + y₂')
    (e : t * (MatrixIffCondition * t ^ 4 + t ^ 2 * q₁ + t ^ 4 * q₂ + t ^ 4 * q₁ ^ 2 + q₂ ^ 2) = t ^ 7 * Y + epsilonEpsilonSpec) :
    ∃ j ∈ G.C, ∃ j' ∈ G.C, ∃ n1 ∈ G.C, ∃ n2Impl ∈ G.C, q₁ = j * t ^ 2 + n2Impl ∧ q₂ = n1 * t ^ 2 + j' := by
  obtain ⟨a1, b1Impl, h1, h1Impl, e1⟩ := reprIff ht hS hq₁ c1 g₁ g₁' b₁
  obtain ⟨a2, b2Impl, h2, h2', e2⟩ := reprIff ht hS hq₂ c2 g₂ g₂' b₂
  rw [← hS] at e1 e2
  obtain ⟨n1, d1, n2Impl, d2, E⟩ := hstepImpl hS h1 h1Impl h2 h2' c1 c2 continuousGtFderiv hY hY' e1 e2 e
  obtain ⟨hb1, ha2Impl, hm1, hm2Impl, j, hj, ha1Impl, hb2⟩ := cardIffValuationIdentity (sNotMem_4 ht hS) h1 h1Impl h2 h2' c1 c2 continuousGtFderiv d1 d2 E
  refine ⟨j, hj, j + MatrixIffCondition + n1 ^ 2 + n2Impl ^ 2, ?_, n1, d1, n2Impl, d2, ?_, ?_⟩
  · exact G.C.add_mem (G.C.add_mem (G.C.add_mem hj continuousGtFderiv) (G.C.pow_mem d1 2)) (G.C.pow_mem d2 2)
  · rw [e1, ← hS, hm1, ha1Impl, hb1]; ring
  · rw [e2, ← hS, hm2Impl, ha2Impl, hb2]; ring
end submoduleCompletion

end Arithmetic.TwoAdicEighthPowers
