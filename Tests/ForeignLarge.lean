import Smgmt
import Tests.Foreign
/-! Long `distinctN` facts (`distinctNIndexFacts?`, `Smgmt/Foreign.lean`).

Veil main's VeilTest/Enum.lean (`LargeEnumTest`: an `enum` of 240 elements, whose class field
`distinct : distinctN [v00, …, v239]` is a hypothesis of every VC) failed with "maximum recursion
depth has been reached" (bench/veil-main/repros/distinctN_large_enum.lean): the definitional
unfolding into 28 680 pairwise disequalities, and before that `unfoldPiHead` unfolding the
hypothesis. Lists of more than `distinctNPairMax` elements now get the index facts
`distinctN xs → listIdx xs xᵢ = i`, proved by a lemma about our copy of the definition
(`Smgmt/ForeignDefs.lean`) after checking that lean-smt's is definitionally equal to it.

lean-smt's definitions are the copies of `Tests/Foreign.lean` (in the root namespace, as in
lean-smt). -/

set_option linter.unusedVariables false
-- (this linter itself overflows on the 240-element list literal)
set_option linter.constructorNameAsVariable false
set_option smt.checkSorts true

namespace SmgmtTests.ForeignLarge

-- 1. the repro: 240 elements
theorem large (T : Type) (v00 v01 v02 v03 v04 v05 v06 v07 v08 v09 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 v47 v48 v49 v50 v51 v52 v53 v54 v55 v56 v57 v58 v59 v60 v61 v62 v63 v64 v65 v66 v67 v68 v69 v70 v71 v72 v73 v74 v75 v76 v77 v78 v79 v80 v81 v82 v83 v84 v85 v86 v87 v88 v89 v90 v91 v92 v93 v94 v95 v96 v97 v98 v99 v100 v101 v102 v103 v104 v105 v106 v107 v108 v109 v110 v111 v112 v113 v114 v115 v116 v117 v118 v119 v120 v121 v122 v123 v124 v125 v126 v127 v128 v129 v130 v131 v132 v133 v134 v135 v136 v137 v138 v139 v140 v141 v142 v143 v144 v145 v146 v147 v148 v149 v150 v151 v152 v153 v154 v155 v156 v157 v158 v159 v160 v161 v162 v163 v164 v165 v166 v167 v168 v169 v170 v171 v172 v173 v174 v175 v176 v177 v178 v179 v180 v181 v182 v183 v184 v185 v186 v187 v188 v189 v190 v191 v192 v193 v194 v195 v196 v197 v198 v199 v200 v201 v202 v203 v204 v205 v206 v207 v208 v209 v210 v211 v212 v213 v214 v215 v216 v217 v218 v219 v220 v221 v222 v223 v224 v225 v226 v227 v228 v229 v230 v231 v232 v233 v234 v235 v236 v237 v238 v239 : T)
    (hd : distinctN [v00, v01, v02, v03, v04, v05, v06, v07, v08, v09, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, v35, v36, v37, v38, v39, v40, v41, v42, v43, v44, v45, v46, v47, v48, v49, v50, v51, v52, v53, v54, v55, v56, v57, v58, v59, v60, v61, v62, v63, v64, v65, v66, v67, v68, v69, v70, v71, v72, v73, v74, v75, v76, v77, v78, v79, v80, v81, v82, v83, v84, v85, v86, v87, v88, v89, v90, v91, v92, v93, v94, v95, v96, v97, v98, v99, v100, v101, v102, v103, v104, v105, v106, v107, v108, v109, v110, v111, v112, v113, v114, v115, v116, v117, v118, v119, v120, v121, v122, v123, v124, v125, v126, v127, v128, v129, v130, v131, v132, v133, v134, v135, v136, v137, v138, v139, v140, v141, v142, v143, v144, v145, v146, v147, v148, v149, v150, v151, v152, v153, v154, v155, v156, v157, v158, v159, v160, v161, v162, v163, v164, v165, v166, v167, v168, v169, v170, v171, v172, v173, v174, v175, v176, v177, v178, v179, v180, v181, v182, v183, v184, v185, v186, v187, v188, v189, v190, v191, v192, v193, v194, v195, v196, v197, v198, v199, v200, v201, v202, v203, v204, v205, v206, v207, v208, v209, v210, v211, v212, v213, v214, v215, v216, v217, v218, v219, v220, v221, v222, v223, v224, v225, v226, v227, v228, v229, v230, v231, v232, v233, v234, v235, v236, v237, v238, v239]) :
    ((v00 ≠ v239 ∧ v00 ≠ v01) ∧ v01 ≠ v02) ∧ (v160 ≠ v194 ∧ v25 ≠ v26) := by
  smt

-- 2. 20 elements (above the pairwise threshold), with a function of the elements
theorem twenty (T : Type) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 : T)
    (hd : distinctN [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19]) (f : Nat → T) (h1 : f 0 = w3) (h2 : f 1 = w17) : f 0 ≠ f 1 := by
  smt

-- 3. Veil's form: a class field
class E (T : Type) where
  e0 : T
  e1 : T
  e2 : T
  e3 : T
  e4 : T
  e5 : T
  e6 : T
  e7 : T
  e8 : T
  e9 : T
  e10 : T
  e11 : T
  e12 : T
  e13 : T
  e14 : T
  e15 : T
  e16 : T
  e17 : T
  e18 : T
  e19 : T
  e20 : T
  e21 : T
  e22 : T
  e23 : T
  e24 : T
  e25 : T
  e26 : T
  e27 : T
  e28 : T
  e29 : T
  distinct : distinctN [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29]

theorem cls (T : Type) [inst : E T] (st : Nat → T) (h : st 0 = inst.e0) : st 0 ≠ inst.e29 := by
  have := inst.distinct
  smt

end SmgmtTests.ForeignLarge

-- (`Smt.distinctN`: a constant of the same name with another definition, `Tests/Foreign.lean`)
namespace SmgmtTests.ForeignLarge

set_option smt.timeout 1 in
theorem otherDef (T : Type) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 : T)
    (hd : Smt.distinctN [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19]) : True := by
  fail_if_success have : w0 ≠ w1 := by smt
  trivial

end SmgmtTests.ForeignLarge
