;; 2026-02-14.  examples/analysis/digits.scm

;; Dependency of files

;; sdmult       sddiv <--   div  -->  graydiv     graymult
;;    ^           ^                      ^           ^
;;      \         |                      |         /
;;         \      |                      |      /
;;            \   |                      |   / 
;;  sdav <--   sdavaux <--  JK  -->  grayavaux --> grayav
;;                ^                      ^
;;                  \                    |
;;                     \                 |
;;                        \              |
;;                         sdcode --> graycode
;;                           ^                            
;;                           |                            
;;                           |                            
;;                           |                            
;;                         digits

#|
(load "~/git/minlog/init.scm")
(set! COMMENT-FLAG #f)
(libload "nat.scm")
(libload "list.scm")
(libload "pos.scm")
(libload "int.scm")
(libload "rat.scm")
(libload "rea.scm")
;; (set! COMMENT-FLAG #t)
|#

(display "loading digits.scm ...") (newline)

(remove-var-name "d") ;will be used as variable name for integers
(add-var-name "d" "e" (py "int"))

(remove-var-name "b") ;will be used as variable name for booleans
(add-var-name "b" (py "boole"))

;; 1.  Signed digits Sd
;; ====================

;; Corresponding to
;; (display-alg "int")
;; int
;; 	IntPos:	pos=>int
;; 	IntZero:	int
;; 	IntNeg:	pos=>int
;; we add the algebra sd in the order positive (R), zero (M), negative (L)

(add-algs "sd" '("SdR" "sd") '("SdM" "sd") '("SdL" "sd"))
(add-var-name "s" (py "sd"))
(add-totality "sd")

;; (display-idpc "TotalSd")

;; TotalSd	with content of type sd
;; 	TotalSdSdR:	TotalSd SdR
;; 	TotalSdSdM:	TotalSd SdM
;; 	TotalSdSdL:	TotalSd SdL

(add-totalnc "sd")

;; (display-idpc "TotalSdNc")

;; TotalSdNc	non-computational
;; 	TotalSdNcSdR:	TotalSdNc SdR
;; 	TotalSdNcSdM:	TotalSdNc SdM
;; 	TotalSdNcSdL:	TotalSdNc SdL

(add-co "TotalSd")

;; ok, coinductively defined predicate constant CoTotalSd added
;; ok, CoTotalSdClause has been added as a new theorem.
;; ok, program constant cCoTotalSdClause: sd=>uysum boole
;; of t-degree 1 added
;; ok, computation rule cCoTotalSdClause -> (Destr sd) added

;; (display-idpc "CoTotalSd")

;; CoTotalSd	with content of type sd
;; CoTotalSdClause:
;; allnc s^(CoTotalSd s^ -> s^ eqd SdR orr s^ eqd SdM oru s^ eqd SdL)

(deanimate "CoTotalSdClause")

;; ok, computation rules of the form cCoTotalSdClause removed

(add-co "TotalSdNc")

;; ok, coinductively defined predicate constant CoTotalSdNc added
;; ok, CoTotalSdNcClause has been added as a new theorem.

;; (display-idpc "CoTotalSdNc")

;; CoTotalSdNc	non-computational
;; CoTotalSdNcClause:
;; all s^(CoTotalSdNc s^ -> s^ eqd SdR ornc s^ eqd SdM ornc s^ eqd SdL)

(add-mr-ids "TotalSd")

;; ok, inductively defined predicate constant TotalSdMR added

;; (display-idpc "TotalSdMR")

;; TotalSdMR	non-computational
;; 	TotalSdSdRMR:	TotalSdMR SdR SdR
;; 	TotalSdSdMMR:	TotalSdMR SdM SdM
;; 	TotalSdSdLMR:	TotalSdMR SdL SdL

(add-co "TotalSdMR")

;; ok, coinductively defined predicate constant CoTotalSdMR added
;; ok, CoTotalSdMRClause has been added as a new theorem.

;; (display-idpc "CoTotalSdMR")

;; CoTotalSdMR	non-computational
;; 	CoTotalSdMRClause:	all s^,s^0(
;;  CoTotalSdMR s^ s^0 -> 
;;  s^ eqd SdR andnc s^0 eqd SdR ornc 
;;  s^ eqd SdM andnc s^0 eqd SdM ornc s^ eqd SdL andnc s^0 eqd SdL)

(add-eqp "sd")

;; ok, inductively defined predicate constant EqPSd added

;; (display-idpc "EqPSd")

;; EqPSd	with content of type sd
;; 	EqPSdSdR:	EqPSd SdR SdR
;; 	EqPSdSdM:	EqPSd SdM SdM
;; 	EqPSdSdL:	EqPSd SdL SdL

(add-eqpnc "sd")

;; ok, inductively defined predicate constant EqPSdNc added

;; (display-idpc "EqPSdNc")

;; EqPSdNc	non-computational
;; 	EqPSdNcSdR:	EqPSdNc SdR SdR
;; 	EqPSdNcSdM:	EqPSdNc SdM SdM
;; 	EqPSdNcSdL:	EqPSdNc SdL SdL

(add-co "EqPSd")

;; ok, coinductively defined predicate constant CoEqPSd added
;; ok, CoEqPSdClause has been added as a new theorem.
;; ok, program constant cCoEqPSdClause: sd=>uysum boole
;; of t-degree 1 added
;; ok, computation rule cCoEqPSdClause -> (Destr sd) added

;; (display-idpc "EqPSd")

;; EqPSd	with content of type sd
;; 	EqPSdSdR:	EqPSd SdR SdR
;; 	EqPSdSdM:	EqPSd SdM SdM
;; 	EqPSdSdL:	EqPSd SdL SdL

;; (deanimate "CoEqPSdClause")
;; Leave it animated since the rhs is simple

(add-co "EqPSdNc")

;; ok, coinductively defined predicate constant CoEqPSdNc added
;; ok, CoEqPSdNcClause has been added as a new theorem.

;; (display-idpc "EqPSdNc")

;; EqPSdNc	non-computational
;; 	EqPSdNcSdR:	EqPSdNc SdR SdR
;; 	EqPSdNcSdM:	EqPSdNc SdM SdM
;; 	EqPSdNcSdL:	EqPSdNc SdL SdL

(add-mr-ids "EqPSd")

;; ok, inductively defined predicate constant EqPSdMR added

;; (display-idpc "EqPSdMR")

;; EqPSdMR	non-computational
;; 	EqPSdSdRMR:	EqPSdMR SdR SdR SdR
;; 	EqPSdSdMMR:	EqPSdMR SdM SdM SdM
;; 	EqPSdSdLMR:	EqPSdMR SdL SdL SdL

(add-co "EqPSdMR")

;; ok, coinductively defined predicate constant CoEqPSdMR added
;; ok, CoEqPSdMRClause has been added as a new theorem.

;; (display-idpc "CoEqPSdMR")

;; CoEqPSdMR	non-computational
;; 	CoEqPSdMRClause:	all s^,s^0,s^1(
;;  CoEqPSdMR s^ s^0 s^1 -> 
;;  s^ eqd SdR andnc s^0 eqd SdR andnc s^1 eqd SdR ornc 
;;  s^ eqd SdM andnc s^0 eqd SdM andnc s^1 eqd SdM ornc 
;;  s^ eqd SdL andnc s^0 eqd SdL andnc s^1 eqd SdL)

;; SdTotalVar
(set-goal "all s TotalSd s")
(use "AllTotalIntro")
(assume "s^" "Ts")
(use "Ts")
;; Proof finished
;; (cp)
(save "SdTotalVar")

;; SdEqToEqD
(set-goal "all s1,s2(s1=s2 -> s1 eqd s2)")
(cases)
(cases)
(assume "Useless")
(use "InitEqD")
(assume "Absurd")
(use "EfEqD")
(use "Absurd")
(assume "Absurd")
(use "EfEqD")
(use "Absurd")
(cases)
(assume "Absurd")
(use "EfEqD")
(use "Absurd")
(assume "Useless")
(use "InitEqD")
(assume "Absurd")
(use "EfEqD")
(use "Absurd")
(cases)
(assume "Absurd")
(use "EfEqD")
(use "Absurd")
(assume "Absurd")
(use "EfEqD")
(use "Absurd")
(assume "Useless")
(use "InitEqD")
;; Proof finished.
;; (cp)
(save "SdEqToEqD")

(add-ids
 (list (list "Sd" (make-arity (py "int")) "sd"))
 '("Sd(IntP One)" "InitSdSdR")
 '("Sd IntZero" "InitSdSdM")
 '("Sd(IntN One)" "InitSdSdL"))

;; ok, inductively defined predicate constant Sd added

;; (display-idpc "Sd")

;; Sd	with content of type sd
;; 	InitSdSdR:	Sd 1
;; 	InitSdSdM:	Sd 0
;; 	InitSdSdL:	Sd(IntN 1)

(add-mr-ids "Sd")

;; ok, inductively defined predicate constant SdMR added

;; (display-idpc "SdMR")

;; SdMR	non-computational
;; 	InitSdSdRMR:	SdMR 1 SdR
;; 	InitSdSdMMR:	SdMR 0 SdM
;; 	InitSdSdLMR:	SdMR(IntN 1)SdL

;; EfSd
(set-goal "allnc d^(F -> Sd d^)")
(assume "d^" "Absurd")
(simp (pf "d^ eqd IntP 1"))
(use "InitSdSdR")
(use "EfEqD")
(use "Absurd")
;; Proof finished.
;; (cp)
(save "EfSd")

;; ok, EfSd has been added as a new theorem.
;; ok, program constant cEfSd: sd
;; of t-degree 1 added

(animate "EfSd")

;; ok, computation rule cEfSd -> SdR added

;; (deanimate "EfSd")
;; Leave it animated since the rhs is simple

;; SdBound
(set-goal "all d(Sd d -> abs d<=1)")
(assume "d" "Sdd")
(elim "Sdd")
(use "Truth")
(use "Truth")
(use "Truth")
;; Proof finished.
;; (cp)
(save "SdBound")

;; SdUMinus
(set-goal "allnc d(Sd d -> Sd(~d))")
(assume "d" "Sdd")
(elim "Sdd")
(use "InitSdSdL")
(use "InitSdSdM")
(use "InitSdSdR")
;; Proof finished.
;; (cp)
(save "SdUMinus")

;; ok, SdUMinus has been added as a new theorem.
;; ok, program constant cSdUMinus: sd=>sd
;; of t-degree 1 added

;; (animate "SdUMinus")

;; ok, computation rule cSdUMinus -> [s0][if s0 SdL SdM SdR] added

;; (deanimate "SdUMinus")

(add-sound "SdUMinus")

;; (cp "SdUMinusSound")

;; (pp "SdUMinusSound")

;; all d,s^(SdMR d s^ -> SdMR(~d)((Rec sd=>sd)s^ SdL SdM SdR))

;; (display-pconst "cSdUMinus")

;; cSdUMinus
;;   comprules
;; 0	cSdUMinus	[s][if s SdL SdM SdR]

(deanimate "SdUMinus")

;; To handle digit calculations without abundant case distinctions we
;; define (i) an embedding into the integers and (ii) an inductive
;; predicate SdInj representing the graph of the injection of the
;; integers a with |a|<=1 into sd.  This predicate is the same as the
;; realizability predicate SdMR.  However, usage of MR predicates is
;; restricted to soundness proofs.

(add-program-constant "SdToInt" (py "sd=>int"))

(add-computation-rules
 "SdToInt SdR" "IntP 1"
 "SdToInt SdM" "IntZero"
 "SdToInt SdL" "IntN 1")

(set-totality-goal "SdToInt")
(fold-alltotal)
(cases)
;; 3-5
(use "TotalVar")
;; 4
(use "TotalVar")
;; 5
(use "TotalVar")
;; Prove finished.
;; (cp)
(save-totality)

(add-program-constant "IntToSd" (py "int=>sd"))

(add-computation-rules
 "IntToSd(IntP p)" "SdR"
 "IntToSd IntZero" "SdM"
 "IntToSd(IntN p)" "SdL")

(set-totality-goal "IntToSd")
(fold-alltotal)
(cases)
;; 3-5
(assume "p")
(use "TotalVar")
;; 4
(use "TotalVar")
;; 5
(assume "p")
(use "TotalVar")
;; Prove finished.
;; (cp)
(save-totality)

;; SdToIntToSdId
(set-goal "all s IntToSd(SdToInt s)=s")
(cases)
(use "Truth")
(use "Truth")
(use "Truth")
;; Proof finished.
;; (cp)
(save "SdToIntToSdId")
(add-rewrite-rule "IntToSd(SdToInt s)" "s")

;; IntToSdToIntId
(set-goal "all d(abs d<=1 -> SdToInt(IntToSd d)=d)")
(cases)
(assume "p" "pBd")
(ng)
(simp "pBd")
(use "Truth")
(assume "Useless")
(use "Truth")
(assume "p" "pBd")
(ng)
(simp "pBd")
(use "Truth")
;; Proof finished.
;; (cp)
(save "IntToSdToIntId")

;; SdSdToInt
(set-goal "all s Sd(SdToInt s)")
(cases)
(ng #t)
(use "InitSdSdR")
(use "InitSdSdM")
(use "InitSdSdL")
;; Proof finished.
;; (cp)
(save "SdSdToInt")

;; SdToSd
(set-goal "allnc d(Sd d -> exl s s=IntToSd d)")
(assume "d" "Sdd")
(elim "Sdd")
(intro 0 (pt "SdR"))
(use "Truth")
(intro 0 (pt "SdM"))
(use "Truth")
(intro 0 (pt "SdL"))
(use "Truth")
;; Proof finished.
;; (cp)
(save "SdToSd")

;; IntTimesSdToSd
(set-goal "allnc d,e(Sd d -> Sd e -> Sd(d*e))")
(assume "d" "e" "Sdd" "Sde")
(elim "Sde")
(use "Sdd")
(use "InitSdSdM")
(elim "Sdd")
(use "InitSdSdL")
(use "InitSdSdM")
(use "InitSdSdR")
;; Proof finished.
;; (cp)
(save "IntTimesSdToSd")

(add-sound "IntTimesSdToSd")

;; (cp "IntTimesSdToSdSound")

;; (pp "IntTimesSdToSdSound")

;; all d,e,s^(
;;  SdMR d s^ -> 
;;  all s^0(
;;   SdMR e s^0 -> 
;;   SdMR(d*e)((Rec sd=>sd)s^0 s^ SdM((Rec sd=>sd)s^ SdL SdM SdR))))

;; (display-pconst "cIntTimesSdToSd")

;; cIntTimesSdToSd
;;   comprules
;; 0	cIntTimesSdToSd	[s,s0][if s0 s SdM [if s SdL SdM SdR]]

(deanimate "IntTimesSdToSd")

(add-ids (list (list "SdInj" (make-arity (py "int") (py "sd"))))
	 '("SdInj 1 SdR" "InitSdSdRInj")
	 '("SdInj 0 SdM" "InitSdSdMInj")
	 '("SdInj(IntN 1)SdL" "InitSdSdLInj"))

;; (display-idpc "SdInj")

;; SdInj	non-computational
;; 	InitSdSdRInj:	SdInj 1 SdR
;; 	InitSdSdMInj:	SdInj 0 SdM
;; 	InitSdSdLInj:	SdInj(IntN 1)SdL

;; EfSdInj
(set-goal "all d^,s^(F -> SdInj d^ s^)")
(assume "d^" "s^" "Absurd")
(simp (pf "d^ eqd IntP 1"))
(simp (pf "s^ eqd SdR"))
(use "InitSdSdRInj")
(use "EfEqD")
(use "Absurd")
(use "EfEqD")
(use "Absurd")
;; Proof finished.
;; (cp)
(save "EfSdInj")

;; SdInjId
(set-goal "all d,s(SdInj d s -> SdToInt s=d)")
(assume "d" "s" "SdInjds")
(elim "SdInjds")
(use "Truth")
(use "Truth")
(use "Truth")
;; Proof finished.
;; (cp)
(save "SdInjId")

;; SdInjIntToSd
(set-goal "all d(abs d<=1 -> SdInj d(IntToSd d))")
(cases)
(assume "p" "pBd")
(ng)
(simp "pBd")
(use "InitSdSdRInj")
(assume "Useless")
(use "InitSdSdMInj")
(assume "p" "pBd")
(ng)
(simp "pBd")
(use "InitSdSdLInj")
;; Proof finished.
;; (cp)
(save "SdInjIntToSd")

;; SdInjIntro
(set-goal "allnc d(Sd d -> exl s SdInj d s)")
(assume "d" "Sdd")
(elim "Sdd")
(intro 0 (pt "SdR"))
(use "InitSdSdRInj")
(intro 0 (pt "SdM"))
(use "InitSdSdMInj")
(intro 0 (pt "SdL"))
(use "InitSdSdLInj")
;; Proof finished.
;; (cp)
(save "SdInjIntro")

(add-sound "SdInjIntro")

;; (cp "SdInjIntroSound")

;; (pp "SdInjIntroSound")

;; all d,s^(
;;  SdMR d s^ -> 
;;  (ExLTMR (cterm (s0) SdInj d s0))
;;  ((Rec sd=>sd)s^(([s^0]s^0)SdR)(([s^0]s^0)SdM)(([s^0]s^0)SdL)))

;; (display-pconst "cSdInjIntro")

;; cSdInjIntro
;;   comprules
;; 0	cSdInjIntro	[s]s

;; (deanimate "SdInjIntro")
;; Leave it animated since the rhs is simple

;; SdInjElim
(set-goal "allnc d all s(SdInj d s -> Sd d)")
(assume "d")
(cases)
;; 3-5
(assume "SdInjSdRd")
(inst-with-to "SdInjId" (pt "d") (pt "SdR") "SdInjSdRd" "SdInjIdInst")
(simp "<-" "SdInjIdInst")
(use "InitSdSdR")
;; 4
(assume "SdInjSdMd")
(inst-with-to "SdInjId" (pt "d") (pt "SdM") "SdInjSdMd" "SdInjIdInst")
(simp "<-" "SdInjIdInst")
(use "InitSdSdM")
;; 5
(assume "SdInjSdLd")
(inst-with-to "SdInjId" (pt "d") (pt "SdL") "SdInjSdLd" "SdInjIdInst")
(simp "<-" "SdInjIdInst")
(use "InitSdSdL")
;; Proof finished.
;; (cp)
(save "SdInjElim")

(add-sound "SdInjElim")

;; (cp "SdInjElimSound")

;; (pp "SdInjElimSound")

;; all d,s(SdInj d s -> SdMR d[if s (([s^]s^)SdR) (([s^]s^)SdM) (([s^]s^)SdL)])

;; (display-pconst "cSdInjElim")

;; all d,s(SdInj d s -> SdMR d[if s (([s^]s^)SdR) (([s^]s^)SdM) (([s^]s^)SdL)])

;; cSdInjElim
;;   comprules
;; 0	cSdInjElim	[s]s

;; (deanimate "SdInjElim")
;; Leave it animated since the rhs is simple

;; 2.  Extended signed digits Sdtwo
;; ================================

;; Corresponding to
;; (display-alg "int")

;; int
;; 	IntPos:	pos=>int
;; 	IntZero:	int
;; 	IntNeg:	pos=>int

;; we add the algebra sdtwo in the order positive (RT, RR for 1, 2),
;; zero (MT), negative (LT, LL for -1, -2)

(add-algs "sdtwo"
	  '("RT" "sdtwo")
	  '("RR" "sdtwo")
	  '("MT" "sdtwo")
	  '("LT" "sdtwo")
	  '("LL" "sdtwo"))
(add-var-name "t" (py "sdtwo"))
(add-totality "sdtwo")

;; (display-idpc "TotalSdtwo")

;; TotalSdtwo	with content of type sdtwo
;; 	TotalSdtwoRT:	TotalSdtwo RT
;; 	TotalSdtwoRR:	TotalSdtwo RR
;; 	TotalSdtwoMT:	TotalSdtwo MT
;; 	TotalSdtwoLT:	TotalSdtwo LT
;; 	TotalSdtwoLL:	TotalSdtwo LL

(add-totalnc "sdtwo")

;; (display-idpc "TotalSdtwoNc")

;; TotalSdtwoNc	non-computational
;; 	TotalSdtwoNcRT:	TotalSdtwoNc RT
;; 	TotalSdtwoNcRR:	TotalSdtwoNc RR
;; 	TotalSdtwoNcMT:	TotalSdtwoNc MT
;; 	TotalSdtwoNcLT:	TotalSdtwoNc LT
;; 	TotalSdtwoNcLL:	TotalSdtwoNc LL

(add-co "TotalSdtwo")

;; ok, coinductively defined predicate constant CoTotalSdtwo added
;; ok, CoTotalSdtwoClause has been added as a new theorem.
;; ok, program constant cCoTotalSdtwoClause: sdtwo=>uysum uysum uysum boole
;; of t-degree 1 added
;; ok, computation rule cCoTotalSdtwoClause -> (Destr sdtwo) added

;; (display-idpc "CoTotalSdtwo")

;; CoTotalSdtwo	with content of type sdtwo
;; 	CoTotalSdtwoClause:	allnc t^(
;;  CoTotalSdtwo t^ -> 
;;  t^ eqd RT orr t^ eqd RR orr t^ eqd MT orr t^ eqd LT oru t^ eqd LL)

;; (deanimate "CoTotalSdtwoClause")
;; Leave it animated since the rhs is simple

;; ok, computation rules of the form cCoTotalSdtwoClause removed

(add-co "TotalSdtwoNc")

;; ok, coinductively defined predicate constant CoTotalSdtwoNc added
;; ok, CoTotalSdtwoNcClause has been added as a new theorem.

;; (display-idpc "CoTotalSdtwoNc")

;; CoTotalSdtwoNc	non-computational
;; 	CoTotalSdtwoNcClause:	all t^(
;;  CoTotalSdtwoNc t^ -> 
;;  t^ eqd RT ornc t^ eqd RR ornc t^ eqd MT ornc t^ eqd LT ornc t^ eqd LL)

(add-mr-ids "TotalSdtwo")

;; ok, inductively defined predicate constant TotalSdtwoMR added

;; (display-idpc "TotalSdtwoMR")

;; TotalSdtwoMR	non-computational
;; 	TotalSdtwoRTMR:	TotalSdtwoMR RT RT
;; 	TotalSdtwoRRMR:	TotalSdtwoMR RR RR
;; 	TotalSdtwoMTMR:	TotalSdtwoMR MT MT
;; 	TotalSdtwoLTMR:	TotalSdtwoMR LT LT
;; 	TotalSdtwoLLMR:	TotalSdtwoMR LL LL

(add-co "TotalSdtwoMR")

;; ok, coinductively defined predicate constant CoTotalSdtwoMR added
;; ok, CoTotalSdtwoMRClause has been added as a new theorem.

;; (display-idpc "CoTotalSdtwoMR")

;; CoTotalSdtwoMR	non-computational
;; 	CoTotalSdtwoMRClause:	all t^,t^0(
;;  CoTotalSdtwoMR t^ t^0 -> 
;;  t^ eqd RT andnc t^0 eqd RT ornc 
;;  t^ eqd RR andnc t^0 eqd RR ornc 
;;  t^ eqd MT andnc t^0 eqd MT ornc 
;;  t^ eqd LT andnc t^0 eqd LT ornc t^ eqd LL andnc t^0 eqd LL)

(add-eqp "sdtwo")

;; ok, inductively defined predicate constant EqPSdtwo added

;; (display-idpc "EqPSdtwo")

;; EqPSdtwo	with content of type sdtwo
;; 	EqPSdtwoRT:	EqPSdtwo RT RT
;; 	EqPSdtwoRR:	EqPSdtwo RR RR
;; 	EqPSdtwoMT:	EqPSdtwo MT MT
;; 	EqPSdtwoLT:	EqPSdtwo LT LT
;; 	EqPSdtwoLL:	EqPSdtwo LL LL

(add-eqpnc "sdtwo")

;; ok, inductively defined predicate constant EqPSdtwoNc added

;; (display-idpc "EqPSdtwo")

;; EqPSdtwo	with content of type sdtwo
;; 	EqPSdtwoRT:	EqPSdtwo RT RT
;; 	EqPSdtwoRR:	EqPSdtwo RR RR
;; 	EqPSdtwoMT:	EqPSdtwo MT MT
;; 	EqPSdtwoLT:	EqPSdtwo LT LT
;; 	EqPSdtwoLL:	EqPSdtwo LL LL

(add-co "EqPSdtwo")

;; ok, coinductively defined predicate constant CoEqPSdtwo added
;; ok, CoEqPSdtwoClause has been added as a new theorem.
;; ok, program constant cCoEqPSdtwoClause: sdtwo=>uysum uysum uysum boole
;; of t-degree 1 added
;; ok, computation rule cCoEqPSdtwoClause -> (Destr sdtwo) added

;; (display-idpc "EqPSdtwo")

;; EqPSdtwo	with content of type sdtwo
;; 	EqPSdtwoRT:	EqPSdtwo RT RT
;; 	EqPSdtwoRR:	EqPSdtwo RR RR
;; 	EqPSdtwoMT:	EqPSdtwo MT MT
;; 	EqPSdtwoLT:	EqPSdtwo LT LT
;; 	EqPSdtwoLL:	EqPSdtwo LL LL

;; (deanimate "CoEqPSdtwoClause")
;; Leave it animated since the rhs is simple

(add-co "EqPSdtwoNc")

;; ok, coinductively defined predicate constant CoEqPSdtwoNc added
;; ok, CoEqPSdtwoNcClause has been added as a new theorem.

;; (display-idpc "EqPSdtwoNc")

;; EqPSdtwoNc	non-computational
;; 	EqPSdtwoNcRT:	EqPSdtwoNc RT RT
;; 	EqPSdtwoNcRR:	EqPSdtwoNc RR RR
;; 	EqPSdtwoNcMT:	EqPSdtwoNc MT MT
;; 	EqPSdtwoNcLT:	EqPSdtwoNc LT LT
;; 	EqPSdtwoNcLL:	EqPSdtwoNc LL LL

(add-mr-ids "EqPSdtwo")

;; ok, inductively defined predicate constant EqPSdtwoMR added

;; (display-idpc "EqPSdtwoMR")

;; EqPSdtwoMR	non-computational
;; 	EqPSdtwoRTMR:	EqPSdtwoMR RT RT RT
;; 	EqPSdtwoRRMR:	EqPSdtwoMR RR RR RR
;; 	EqPSdtwoMTMR:	EqPSdtwoMR MT MT MT
;; 	EqPSdtwoLTMR:	EqPSdtwoMR LT LT LT
;; 	EqPSdtwoLLMR:	EqPSdtwoMR LL LL LL

(add-co "EqPSdtwoMR")

;; ok, coinductively defined predicate constant CoEqPSdtwoMR added
;; ok, CoEqPSdtwoMRClause has been added as a new theorem.

;; (display-idpc "CoEqPSdtwoMR")

;; CoEqPSdtwoMR	non-computational
;; 	CoEqPSdtwoMRClause:	all t^,t^0,t^1(
;;  CoEqPSdtwoMR t^ t^0 t^1 -> 
;;  t^ eqd RT andnc t^0 eqd RT andnc t^1 eqd RT ornc 
;;  t^ eqd RR andnc t^0 eqd RR andnc t^1 eqd RR ornc 
;;  t^ eqd MT andnc t^0 eqd MT andnc t^1 eqd MT ornc 
;;  t^ eqd LT andnc t^0 eqd LT andnc t^1 eqd LT ornc 
;;  t^ eqd LL andnc t^0 eqd LL andnc t^1 eqd LL)

;; SdtwoTotalVar
(set-goal "all t TotalSdtwo t")
(use "AllTotalIntro")
(assume "t^" "Tt")
(use "Tt")
;; Proof finished
;; (cp)
(save "SdtwoTotalVar")

;; SdtwoEqToEqD
(set-goal "all t1,t2(t1=t2 -> t1 eqd t2)")
(cases)
(cases)
(assume "Useless")
(use "InitEqD")
(assume "Absurd")
(use "EfEqD")
(use "Absurd")
(assume "Absurd")
(use "EfEqD")
(use "Absurd")
(assume "Absurd")
(use "EfEqD")
(use "Absurd")
(assume "Absurd")
(use "EfEqD")
(use "Absurd")
(cases)
(assume "Absurd")
(use "EfEqD")
(use "Absurd")
(assume "Useless")
(use "InitEqD")
(assume "Absurd")
(use "EfEqD")
(use "Absurd")
(assume "Absurd")
(use "EfEqD")
(use "Absurd")
(assume "Absurd")
(use "EfEqD")
(use "Absurd")
(cases)
(assume "Absurd")
(use "EfEqD")
(use "Absurd")
(assume "Absurd")
(use "EfEqD")
(use "Absurd")
(assume "Useless")
(use "InitEqD")
(assume "Absurd")
(use "EfEqD")
(use "Absurd")
(assume "Absurd")
(use "EfEqD")
(use "Absurd")
(cases)
(assume "Absurd")
(use "EfEqD")
(use "Absurd")
(assume "Absurd")
(use "EfEqD")
(use "Absurd")
(assume "Absurd")
(use "EfEqD")
(use "Absurd")
(assume "Useless")
(use "InitEqD")
(assume "Absurd")
(use "EfEqD")
(use "Absurd")
(cases)
(assume "Absurd")
(use "EfEqD")
(use "Absurd")
(assume "Absurd")
(use "EfEqD")
(use "Absurd")
(assume "Absurd")
(use "EfEqD")
(use "Absurd")
(assume "Absurd")
(use "EfEqD")
(use "Absurd")
(assume "Useless")
(use "InitEqD")
;; Proof finished.
;; (cp)
(save "SdtwoEqToEqD")

(add-ids
 (list (list "Sdtwo" (make-arity (py "int")) "sdtwo"))
 '("Sdtwo(IntP One)" "InitSdtwoRT")
 '("Sdtwo(IntP(SZero One))" "InitSdtwoRR")
 '("Sdtwo IntZero" "InitSdtwoMT")
 '("Sdtwo(IntN One)" "InitSdtwoLT")
 '("Sdtwo(IntN(SZero One))" "InitSdtwoLL"))

;; ok, inductively defined predicate constant Sdtwo added

;; (display-idpc "Sdtwo")

;; Sdtwo	with content of type sdtwo
;; 	InitSdtwoRT:	Sdtwo 1
;; 	InitSdtwoRR:	Sdtwo 2
;; 	InitSdtwoMT:	Sdtwo 0
;; 	InitSdtwoLT:	Sdtwo(IntN 1)
;; 	InitSdtwoLL:	Sdtwo(IntN 2)

(add-mr-ids "Sdtwo")

;; ok, inductively defined predicate constant SdtwoMR added

;; (display-idpc "SdtwoMR")

;; SdtwoMR	non-computational
;; 	InitSdtwoRTMR:	SdtwoMR 1 RT
;; 	InitSdtwoRRMR:	SdtwoMR 2 RR
;; 	InitSdtwoMTMR:	SdtwoMR 0 MT
;; 	InitSdtwoLTMR:	SdtwoMR(IntN 1)LT
;; 	InitSdtwoLLMR:	SdtwoMR(IntN 2)LL

;; EfSdtwo
(set-goal "allnc d^(F -> Sdtwo d^)")
(assume "d^" "Absurd")
(simp (pf "d^ eqd IntP 1"))
(use "InitSdtwoRT")
(use "EfEqD")
(use "Absurd")
;; Proof finished.
;; (cp)
(save "EfSdtwo")

;; ok, EfSdtwo has been added as a new theorem.
;; ok, program constant cEfSdtwo: sdtwo
;; of t-degree 1 added

(animate "EfSdtwo")

;; ok, computation rule cEfSdtwo -> RT added

;; (deanimate "EfSdtwo")
;; Leave it animated since the rhs is simple

;; SdtwoBound
(set-goal "all i(Sdtwo i -> abs i<=2)")
(assume "i" "Sdtwoi")
(elim "Sdtwoi")
(use "Truth")
(use "Truth")
(use "Truth")
(use "Truth")
(use "Truth")
;; Proof finished.
;; (cp)
(save "SdtwoBound")

;; SdtwoIntUMinus
(set-goal "allnc i(Sdtwo i -> Sdtwo(~i))")
(assume "i" "Sdtwoi")
(elim "Sdtwoi")
(use "InitSdtwoLT")
(use "InitSdtwoLL")
(use "InitSdtwoMT")
(use "InitSdtwoRT")
(use "InitSdtwoRR")
;; Proof finished.
;; (cp)
(save "SdtwoIntUMinus")

;; ok, SdtwoIntUMinus has been added as a new theorem.
;; ok, program constant cSdtwoIntUMinus: sdtwo=>sdtwo
;; of t-degree 1 added

;; (animate "SdtwoIntUMinus")

;; ok, computation rule cSdtwoIntUMinus -> [t0][if t0 LT LL MT RT RR] added

;; (deanimate "SdtwoIntUMinus")

(add-sound "SdtwoIntUMinus")

;; (cp "SdtwoIntUMinusSound")

;; (pp "SdtwoIntUMinusSound")

;; all i,t^(SdtwoMR i t^ -> SdtwoMR(~i)((Rec sdtwo=>sdtwo)t^ LT LL MT RT RR))

;; (display-pconst "cSdtwoIntUMinus")

;; cSdtwoIntUMinus
;;   comprules
;; 0	cSdtwoIntUMinus	[t][if t LT LL MT RT RR]

(deanimate "SdtwoIntUMinus")

;; To handle digit calculations without abundant case distinctions we
;; define (i) an embedding into the integers and (ii) an inductive
;; predicate SdtwoInj representing the graph of the injection of the
;; integers a with |a|<=2 into sdtwo.  This predicate is the same as
;; the realizability predicate SdtwoMR.  However, usage of MR
;; predicates is restricted to soundness proofs.

(add-program-constant "SdtwoToInt" (py "sdtwo=>int"))
(add-computation-rules
 "SdtwoToInt RT" "IntP 1"
 "SdtwoToInt RR" "IntP 2"
 "SdtwoToInt MT" "IntZero"
 "SdtwoToInt LT" "IntN 1"
 "SdtwoToInt LL" "IntN 2")

(set-totality-goal "SdtwoToInt")
(use "AllTotalElim")
(cases)
(use "IntTotalVar")
(use "IntTotalVar")
(use "IntTotalVar")
(use "IntTotalVar")
(use "IntTotalVar")
;; Prove finished.
;; (cp)
(save-totality)

(add-program-constant "PosToSdtwo" (py "pos=>sdtwo"))

(add-computation-rules
 "PosToSdtwo One" "RT"
 "PosToSdtwo(SZero p)" "RR"
 "PosToSdtwo(SOne p)" "RR")

(set-totality-goal "PosToSdtwo")
(use "AllTotalElim")
(cases)
(use "SdtwoTotalVar")
(assume "p")
(use "SdtwoTotalVar")
(assume "p")
(use "SdtwoTotalVar")
;; Proof finished.
;; (cp)
(save-totality) 

(add-program-constant "SdtwoUMinus" (py "sdtwo=>sdtwo"))

(add-computation-rules
 "SdtwoUMinus RT" "LT"
 "SdtwoUMinus RR" "LL"
 "SdtwoUMinus MT" "MT"
 "SdtwoUMinus LT" "RT"
 "SdtwoUMinus LL" "RR")

(set-totality-goal "SdtwoUMinus")
(use "AllTotalElim")
(cases)
(use "SdtwoTotalVar")
(use "SdtwoTotalVar")
(use "SdtwoTotalVar")
(use "SdtwoTotalVar")
(use "SdtwoTotalVar")
;; Proof finished.
;; (cp)
(save-totality) 

(add-program-constant "IntToSdtwo" (py "int=>sdtwo"))

(add-computation-rules
 "IntToSdtwo(IntP p)" "PosToSdtwo p"
 "IntToSdtwo IntZero" "MT"
 "IntToSdtwo(IntN p)" "SdtwoUMinus(PosToSdtwo p)")

(set-totality-goal "IntToSdtwo")
(use "AllTotalElim")
(cases)
(assume "p")
(use "SdtwoTotalVar")
(use "SdtwoTotalVar")
(assume "p")
(use "SdtwoTotalVar")
;; Proof finished.
;; (cp)
(save-totality) 

;; SdtwoToIntToSdtwoId
(set-goal "all t IntToSdtwo(SdtwoToInt t)=t")
(cases)
(use "Truth")
(use "Truth")
(use "Truth")
(use "Truth")
(use "Truth")
;; Proof finished.
;; (cp)
(save "SdtwoToIntToSdtwoId")

;; IntToSdtwoToIntId
(set-goal "all i(abs i<=2 -> SdtwoToInt(IntToSdtwo i)=i)")
(cases)
(cases)
(assume "Useless")
(use "Truth")
(cases)
(assume "Useless")
(use "Truth")
(assume "p" "Absurd")
(use "EfAtom")
(use "Absurd")
(assume "p" "Absurd")
(use "EfAtom")
(use "Absurd")
(assume "p" "Absurd")
(use "EfAtom")
(use "Absurd")
;; 3
(assume "Useless")
(use "Truth")
;; 4
(cases)
(assume "Useless")
(use "Truth")
(cases)
(assume "Useless")
(use "Truth")
(assume "p" "Absurd")
(use "EfAtom")
(use "Absurd")
(assume "p" "Absurd")
(use "EfAtom")
(use "Absurd")
(assume "p" "Absurd")
(use "EfAtom")
(use "Absurd")
;; Proof finished.
;; (cp)
(save "IntToSdtwoToIntId")

(add-ids (list (list "SdtwoInj" (make-arity (py "int") (py "sdtwo"))))
	 '("SdtwoInj 1 RT" "InitSdtwoRTInj")
	 '("SdtwoInj 2 RR" "InitSdtwoRRInj")
	 '("SdtwoInj 0 MT" "InitSdtwoMTInj")
	 '("SdtwoInj(IntN 1)LT" "InitSdtwoLTInj")
	 '("SdtwoInj(IntN 2)LL" "InitSdtwoLLInj"))

;; ok, inductively defined predicate constant SdtwoInj added

;; (display-idpc "SdtwoInj")

;; SdtwoInj	non-computational
;; 	InitSdtwoRTInj:	SdtwoInj 1 RT
;; 	InitSdtwoRRInj:	SdtwoInj 2 RR
;; 	InitSdtwoMTInj:	SdtwoInj 0 MT
;; 	InitSdtwoLTInj:	SdtwoInj(IntN 1)LT
;; 	InitSdtwoLLInj:	SdtwoInj(IntN 2)LL

;; EfSdtwoInj
(set-goal "all d,t(F -> SdtwoInj d t)")
(assume "d" "t" "Absurd")
(simp (pf "d=1"))
(simp (pf "t=RT"))
(use "InitSdtwoRTInj")
(use "EfAtom")
(use "Absurd")
(use "EfAtom")
(use "Absurd")
;; Proof finished.
;; (cp)
(save "EfSdtwoInj")

;; SdtwoInjId
(set-goal "all i,t(SdtwoInj i t -> SdtwoToInt t=i)")
(assume "i" "t" "SdtwoInjsit")
(elim "SdtwoInjsit")
(use "Truth")
(use "Truth")
(use "Truth")
(use "Truth")
(use "Truth")
;; Proof finished.
;; (cp)
(save "SdtwoInjId")

;; SdtwoInjIntro
(set-goal "allnc i(Sdtwo i -> exl t SdtwoInj i t)")
(assume "i" "Sdtwoi")
(elim "Sdtwoi")
;; 3-7
(intro 0 (pt "RT"))
(use "InitSdtwoRTInj")
;; 4
(intro 0 (pt "RR"))
(use "InitSdtwoRRInj")
;; 5
(intro 0 (pt "MT"))
(use "InitSdtwoMTInj")
;; 6
(intro 0 (pt "LT"))
(use "InitSdtwoLTInj")
;; 7
(intro 0 (pt "LL"))
(use "InitSdtwoLLInj")
;; Proof finished.
;; (cp)
(save "SdtwoInjIntro")

(add-sound "SdtwoInjIntro")

;; (cp "SdtwoInjIntroSound")

;; (pp "SdtwoInjIntroSound")

;; all i,t^(
;;  SdtwoMR i t^ -> 
;;  (ExLTMR (cterm (t0) SdtwoInj i t0))
;;  ((Rec sdtwo=>sdtwo)t^(([t^0]t^0)RT)(([t^0]t^0)RR)(([t^0]t^0)MT)
;;   (([t^0]t^0)LT)
;;   (([t^0]t^0)LL)))

;; (display-pconst "cSdtwoInjIntro")

;; cSdtwoInjIntro
;;   comprules
;; 0	cSdtwoInjIntro	[t]t

;; (deanimate "SdtwoInjIntro")
;; Leave it animated since the rhs is simple

;; SdtwoInjElim
(set-goal "allnc i all t(SdtwoInj i t -> Sdtwo i)")
(assume "i")
(cases)
;; 3-7
(assume "SdtwoRTi")
(inst-with-to "SdtwoInjId" (pt "i") (pt "RT") "SdtwoRTi" "SdtwoInjIdInst")
(simp "<-" "SdtwoInjIdInst")
(use "InitSdtwoRT")
;; 4
(assume "SdtwoRRi")
(inst-with-to "SdtwoInjId" (pt "i") (pt "RR") "SdtwoRRi" "SdtwoInjIdInst")
(simp "<-" "SdtwoInjIdInst")
(use "InitSdtwoRR")
;; 5
(assume "SdtwoMTi")
(inst-with-to "SdtwoInjId" (pt "i") (pt "MT") "SdtwoMTi" "SdtwoInjIdInst")
(simp "<-" "SdtwoInjIdInst")
(use "InitSdtwoMT")
;; 6
(assume "SdtwoLTi")
(inst-with-to "SdtwoInjId" (pt "i") (pt "LT") "SdtwoLTi" "SdtwoInjIdInst")
(simp "<-" "SdtwoInjIdInst")
(use "InitSdtwoLT")
;; 7
(assume "SdtwoLLi")
(inst-with-to "SdtwoInjId" (pt "i") (pt "LL") "SdtwoLLi" "SdtwoInjIdInst")
(simp "<-" "SdtwoInjIdInst")
(use "InitSdtwoLL")
;; Proof finished.
;; (cp)
(save "SdtwoInjElim")

(add-sound "SdtwoInjElim")

;; (cp "SdtwoInjElimSound")

;; (pp "SdtwoInjElimSound")

;; all i,t(
;;  SdtwoInj i t -> 
;;  SdtwoMR i
;;  [if t (([t^]t^)RT) (([t^]t^)RR) (([t^]t^)MT) (([t^]t^)LT) (([t^]t^)LL)])

;; (display-pconst "cSdtwoInjElim")

;; cSdtwoInjElim
;;   comprules
;; 0	cSdtwoInjElim	[t]t

;; (deanimate "SdtwoInjElim")
;; Leave it animated since the rhs is simple

;; SdtwoInjIntToSdtwo
(set-goal "all d(abs d<=2 -> SdtwoInj d(IntToSdtwo d))")
(cases)
;; 2-4
(cases)
(assume "Useless")
(use "InitSdtwoRTInj")
(cases)
(assume "Useless")
(use "InitSdtwoRRInj")
(assume "p" "Absurd")
(use "EfSdtwoInj")
(use "Absurd")
(assume "p" "Absurd")
(use "EfSdtwoInj")
(use "Absurd")
(assume "p" "Absurd")
(use "EfSdtwoInj")
(use "Absurd")
;; 3
(assume "Useless")
(use "InitSdtwoMTInj")
;; 4
(cases)
(assume "Useless")
(use "InitSdtwoLTInj")
(cases)
(assume "Useless")
(use "InitSdtwoLLInj")
(assume "p" "Absurd")
(use "EfSdtwoInj")
(use "Absurd")
(assume "p" "Absurd")
(use "EfSdtwoInj")
(use "Absurd")
(assume "p" "Absurd")
(use "EfSdtwoInj")
(use "Absurd")
;; Proof finished.
;; (cp)
(save "SdtwoInjIntToSdtwo")

;; IntPlusSdToSdtwo
(set-goal "allnc d,e(Sd d -> Sd e -> Sdtwo(d+e))")
(assume "d" "e" "Sdd" "Sde")
(assert "exl s1 SdInj d s1")
(use "SdInjIntro")
(use "Sdd")
(assume "ExHyp1")
(by-assume "ExHyp1" "s1" "s1Prop")
(assert "exl s2 SdInj e s2")
(use "SdInjIntro")
(use "Sde")
(assume "ExHyp2")
(by-assume "ExHyp2" "s2" "s2Prop")
(use "SdtwoInjElim" (pt "IntToSdtwo(SdToInt s1+SdToInt s2)"))
(simp (pf "SdToInt s1+SdToInt s2=d+e"))
(use "SdtwoInjIntToSdtwo")
;; ?_20:abs(d+e)<=2
(use "IntLeTrans" (pt "abs d+abs e"))
(use "IntLeAbsPlus")
(use "IntLeTrans" (pt "IntP 1+IntP 1"))
(use "IntLeMonPlus")
(use "SdBound")
(use "Sdd")
(use "SdBound")
(use "Sde")
(use "Truth")
;; ?_19:SdToInt s1+SdToInt s2=d+e
(inst-with-to "SdInjId" (pt "d") (pt "s1") "s1Prop" "SdInjIdInst1")
(inst-with-to "SdInjId" (pt "e") (pt "s2") "s2Prop" "SdInjIdInst2")
(simp "SdInjIdInst1")
(simp "SdInjIdInst2")
(use "Truth")
;; Proof finished.
;; (cp)
(save "IntPlusSdToSdtwo")

(add-sound "IntPlusSdToSdtwo")

;; (cp "IntPlusSdToSdtwoSound")

;; (pp "IntPlusSdToSdtwoSound")

;; all d,e,s^(
;;  SdMR d s^ -> 
;;  all s^0(
;;   SdMR e s^0 -> 
;;   SdtwoMR(d+e)
;;   (([s]
;;      ([s^1]
;;        ([s0,(sd=>sdtwo)](sd=>sdtwo)s0)s^1
;;        ([s0]cSdtwoInjElim(IntToSdtwo(SdToInt s+SdToInt s0))))
;;      (cSdInjIntro s^0))
;;    (cSdInjIntro s^))))

;; (display-pconst "cIntPlusSdToSdtwo")

;; cIntPlusSdToSdtwo
;;   comprules
;; 0
;;  cIntPlusSdToSdtwo
;; [s,s0]cSdtwoInjElim(IntToSdtwo(SdToInt(cSdInjIntro s)+SdToInt(cSdInjIntro s0)))

(deanimate "IntPlusSdToSdtwo")

;; SdtwoToSdtwoToIntValue
(set-goal "allnc i(Sdtwo i -> exl t SdtwoToInt t=i)")
(assume "i" "Sdtwoi")
(inst-with-to "SdtwoInjIntro" (pt "i") "Sdtwoi" "SdtwoInjIntroInst")
(by-assume "SdtwoInjIntroInst" "t" "tProp")
(intro 0 (pt "t"))
(use "SdtwoInjId")
(use "tProp")
;; Proof finished.
;; (cp)
(save "SdtwoToSdtwoToIntValue")

(add-sound "SdtwoToSdtwoToIntValue")

;; (cp "SdtwoToSdtwoToIntValueSound")

;; (pp "SdtwoToSdtwoToIntValueSound")

;; all i,t^(
;;  SdtwoMR i t^ -> 
;;  (ExLTMR (cterm (t0) SdtwoToInt t0=i))(([t]([t^0]t^0)t)(cSdtwoInjIntro t^)))

(deanimate "SdtwoToSdtwoToIntValue")

;; 3.  Proper signed digits Psd
;; ============================

(add-ids
 (list (list "Psd" (make-arity (py "int")) "boole"))
 '("Psd(IntP One)" "InitPsdTrue")
 '("Psd(IntN One)" "InitPsdFalse"))

;; ok, inductively defined predicate constant Psd added

;; (display-idpc "Psd")

;; Psd	with content of type boole
;; 	InitPsdTrue:	Psd 1
;; 	InitPsdFalse:	Psd(IntN 1)

(add-mr-ids "Psd")

;; ok, inductively defined predicate constant PsdMR added

;; (display-idpc "PsdMR")

;; PsdMR	non-computational
;; 	InitPsdTrueMR:	PsdMR 1 True
;; 	InitPsdFalseMR:	PsdMR(IntN 1)False

;; EfPsd
(set-goal "allnc d^(F -> Psd d^)")
(assume "d^" "Absurd")
(simp (pf "d^ eqd IntP 1"))
(use "InitPsdTrue")
(use "EfEqD")
(use "Absurd")
;; Proof finished.
;; (cp)
(save "EfPsd")

;; ok, EfPsd has been added as a new theorem.
;; ok, program constant cEfPsd: boole
;; of t-degree 1 added

(animate "EfPsd")

;; ok, computation rule cEfPsd -> True added

;; (deanimate "EfPsd")
;; Leave it animated since the rhs is simple

;; PsdToAbsOne
(set-goal "all d(Psd d -> abs d=1)")
(assume "d" "Psdd")
(elim "Psdd")
(use "Truth")
(use "Truth")
;; Proof finished.
;; (cp)
(save "PsdToAbsOne")

;; PsdToSd
(set-goal "allnc d(Psd d -> Sd d)")
(assume "d" "Psdd")
(elim "Psdd")
(use "InitSdSdR")
(use "InitSdSdL")
;; Proof finished.
;; (cp)
(save "PsdToSd")

;; ok, PsdToSd has been added as a new theorem.
;; ok, program constant cPsdToSd: boole=>sd
;; of t-degree 1 added

;; (animate "PsdToSd")

;; ok, computation rule cPsdToSd -> [w0][if w0 SdR SdL] added

;; (deanimate "PsdToSd")

(add-sound "PsdToSd")

;; (cp "PsdToSdSound")

;; (pp "PsdToSdSound")

;; all d,w^(PsdMR d w^ -> SdMR d((Rec boole=>sd)w^ SdR SdL))

;; (display-pconst "cPsdToSd")

;; cPsdToSd
;;   comprules
;; 0	cPsdToSd	[w][if w SdR SdL]

(deanimate "PsdToSd")

;; PsdToSdtwo
(set-goal "allnc d(Psd d -> Sdtwo d)")
(assume "d" "Psdd")
(elim "Psdd")
(use "InitSdtwoRT")
(use "InitSdtwoLT")
;; Proof finished.
;; (cp)
(save "PsdToSdtwo")

(add-sound "PsdToSdtwo")

;; (cp "PsdToSdtwoSound")

;; (pp "PsdToSdtwoSound")

;; all d,w^(PsdMR d w^ -> SdtwoMR d((Rec boole=>sdtwo)w^ RT LT))

;; (display-pconst "cPsdToSdtwo")

;; cPsdToSdtwo
;;   comprules
;; 0	cPsdToSdtwo	[w][if w RT LT]

(deanimate "PsdToSdtwo")

;; PsdUMinus
(set-goal "allnc d(Psd d -> Psd(~d))")
(assume "d" "Psdd")
(elim "Psdd")
(use "InitPsdFalse")
(use "InitPsdTrue")
;; Proof finished.
;; (cp)
(save "PsdUMinus")

;; ok, PsdUMinus has been added as a new theorem.
;; ok, program constant cPsdUMinus: boole=>boole
;; of t-degree 1 added

;; (display-pconst "cPsdUMinus")

;; cPsdUMinus

;; (animate "PsdUMinus")

;; ok, computation rule cPsdUMinus -> [w0][if w0 False True] added

;; (deanimate "PsdUMinus")

(add-sound "PsdUMinus")

;; (cp "PsdUMinusSound")

;; (pp "PsdUMinusSound")

;; all d,w^(PsdMR d w^ -> PsdMR(~d)((Rec boole=>boole)w^ False True))

;; (display-pconst "cPsdUMinus")

;; cPsdUMinus
;;   comprules
;; 0	cPsdUMinus	[w][if w False True]

(deanimate "PsdUMinus")

;; To handle digit calculations without abundant case distinctions we
;; define (i) embeddings into the integers and (ii) the inductive
;; predicate PsdInj representing the graph of the injection of the
;; integers a with |a|=1 into boole.  This predicate is the same as
;; the realizability predicate PsdMR.  However, usage of MR predicates
;; is restricted to soundness proofs.

(add-program-constant "BooleToInt" (py "boole=>int"))

(add-computation-rules
 "BooleToInt True" "IntP 1"
 "BooleToInt False" "IntN 1")

(set-totality-goal "BooleToInt")
(use "AllTotalElim")
(cases)
(use "IntTotalVar")
(use "IntTotalVar")
;; Prove finished.
;; (cp)
(save-totality)

(add-program-constant "IntToBoole" (py "int=>boole"))

(add-computation-rules
 "IntToBoole(IntP p)" "True"
 "IntToBoole IntZero" "True"
 "IntToBoole(IntN p)" "False")

(set-totality-goal "IntToBoole")
(use "AllTotalElim")
(cases)
(assume "p")
(use "BooleTotalVar")
(use "BooleTotalVar")
(assume "p")
(use "BooleTotalVar")
;; Prove finished.
;; (cp)
(save-totality)

;; BooleToIntToBooleId
(set-goal "all boole IntToBoole(BooleToInt boole)=boole")
(cases)
(use "Truth")
(use "Truth")
;; Proof finished.
;; (cp)
(save "BooleToIntToBooleId")

;; IntToBooleToIntId
(set-goal "all d(abs d=1 -> BooleToInt(IntToBoole d)=d)")
(cases)
(assume "p" "pProp")
(ng)
(simp "pProp")
(use "Truth")
(assume "Absurd")
(use "EfAtom")
(use "Absurd")
(assume "p" "pProp")
(ng)
(simp "pProp")
(use "Truth")
;; Proof finished.
;; (cp)
(save "IntToBooleToIntId")

;; (display-idpc "Psd")

;; Psd	with content of type boole
;; 	InitPsdTrue:	Psd 1
;; 	InitPsdFalse:	Psd(IntN 1)

(add-ids (list (list "PsdInj" (make-arity (py "int") (py "boole"))))
	 '("PsdInj 1 True" "InitPsdTrueInj")
	 '("PsdInj(IntN 1)False" "InitPsdFalseInj"))

;; ok, inductively defined predicate constant PsdInj added

;; (display-idpc "PsdInj")

;; PsdInj	non-computational
;; 	InitPsdTrueInj:	PsdInj 1 True
;; 	InitPsdFalseInj:	PsdInj(IntN 1)False

;; EfPsdInj
(set-goal "all d^,boole^(F -> PsdInj d^ boole^)")
(assume "d^" "boole^" "Absurd")
(simp (pf "d^ eqd IntP 1"))
(simp (pf "boole^ eqd True"))
(use "InitPsdTrueInj")
(use "EfEqD")
(use "Absurd")
(use "EfEqD")
(use "Absurd")
;; Proof finished.
;; (cp)
(save "EfPsdInj")

;; PsdInjId
(set-goal "all d,boole(PsdInj d boole -> BooleToInt boole=d)")
(assume "d" "boole" "PsdInjHyp")
(elim "PsdInjHyp")
(use "Truth")
(use "Truth")
;; Proof finished.
;; (cp)
(save "PsdInjId")

;; PsdInjIntro
(set-goal "allnc d(Psd d -> exl boole PsdInj d boole)")
(assume "d" "Psdd")
(elim "Psdd")
(intro 0 (pt "True"))
(use "InitPsdTrueInj")
(intro 0 (pt "False"))
(use "InitPsdFalseInj")
;; Proof finished.
;; (cp)
(save "PsdInjIntro")

(add-sound "PsdInjIntro")

;; (cp "PsdInjIntroSound")

;; (pp "PsdInjIntroSound")

;; all d,w^(
;;  PsdMR d w^ -> 
;;  (ExLTMR (cterm (boole) PsdInj d boole))
;;  ((Rec boole=>boole)w^(([w^0]w^0)True)(([w^0]w^0)False)))

;; (display-pconst "cPsdInjIntro")

;; cPsdInjIntro
;;   comprules
;; 0	cPsdInjIntro	[w]w

;; (deanimate "PsdInjIntro")
;; Leave it animated since the rhs is simple

;; PsdInjElim
(set-goal "allnc d all boole(PsdInj d boole -> Psd d)")
(assume "d")
(cases)
;; 3,4
(assume "PsdInjTrue")
(inst-with-to "PsdInjId" (pt "d") (pt "True") "PsdInjTrue" "PsdInjIdInst")
(simp "<-" "PsdInjIdInst")
(use "InitPsdTrue")
;; 4
(assume "PsdInjFalse")
(inst-with-to "PsdInjId" (pt "d") (pt "False") "PsdInjFalse" "PsdInjIdInst")
(simp "<-" "PsdInjIdInst")
(use "InitPsdFalse")
;; Proof finished.
; (cp)
(save "PsdInjElim")

(add-sound "PsdInjElim")

;; (cp "PsdInjElimSound")

;; (pp "PsdInjElimSound")

;; all d,boole(
;;  PsdInj d boole -> PsdMR d[if boole (([w^]w^)True) (([w^]w^)False)])

;; (display-pconst "cPsdInjElim")

;; cPsdInjElim
;;   comprules
;; 0	cPsdInjElim	[w]w

;; (deanimate "PsdInjElim")
;; Leave it animated since the rhs is simple

;; PsdToBooleToIntValue
(set-goal "allnc d(Psd d -> exl boole BooleToInt boole=d)")
(assume "d" "Psdd")
(inst-with-to "PsdInjIntro" (pt "d") "Psdd" "PsdInjIntroInst")
(by-assume "PsdInjIntroInst" "b" "booleProp")
(intro 0 (pt "b"))
(use "PsdInjId")
(use "booleProp")
;; Proof finished.
;; (cp)
(save "PsdToBooleToIntValue")

;; ok, PsdToBooleToIntValue has been added as a new theorem.
;; ok, program constant cPsdToBooleToIntValue: boole=>boole
;; of t-degree 1 added

(add-sound "PsdToBooleToIntValue")

;; (cp "PsdToBooleToIntValueSound")

;; (pp "PsdToBooleToIntValueSound")

;; all d,w^(
;;  PsdMR d w^ -> 
;;  (ExLTMR (cterm (boole) BooleToInt boole=d))
;;  (([b]([w^0]w^0)b)(cPsdInjIntro w^)))

;; (display-pconst "cPsdToBooleToIntValue")

;; cPsdToBooleToIntValue
;;   comprules
;; 0	cPsdToBooleToIntValue	[w]w

;; (deanimate "PsdToBooleToIntValue")
;; Leave it animated since the rhs is simple

;; PsdInjIntToBoole
(set-goal "all d(abs d=1 -> PsdInj d(IntToBoole d))")
(cases)
(assume "p" "pProp")
(ng)
(simp "pProp")
(use "InitPsdTrueInj")
(assume "Absurd")
(use "EfPsdInj")
(use "Absurd")
(assume "p" "pProp")
(ng)
(simp "pProp")
(use "InitPsdFalseInj")
;; Proof finished.
;; (cp)
(save "PsdInjIntToBoole")

;; IntTimesSdtwoPsdToSdtwo
(set-goal "allnc i,d(Sdtwo i -> Psd d -> Sdtwo(i*d))")
(assume "i" "d" "Sdtwoi")
(elim "Sdtwoi")
;; 3-7
(assume "Psdd")
(elim "Psdd")
;; 9,10
(ng)
(use "InitSdtwoRT")
;; 10
(ng)
(use "InitSdtwoLT")
;; 4
(assume "Psdd")
(elim "Psdd")
;; 14,15
(ng)
(use "InitSdtwoRR")
;; 15
(ng)
(use "InitSdtwoLL")
;; 5
(assume "Psdd")
(elim "Psdd")
;; 19,20
(ng)
(use "InitSdtwoMT")
;; 20
(ng)
(use "InitSdtwoMT")
;; 6
(assume "Psdd")
(elim "Psdd")
;; 24,25
(ng)
(use "InitSdtwoLT")
;; 25
(ng)
(use "InitSdtwoRT")
;; 7
(assume "Psdd")
(elim "Psdd")
;; 29,30
(ng)
(use "InitSdtwoLL")
;; 30
(ng)
(use "InitSdtwoRR")
;; Proof finished.
;; (cp)
(save "IntTimesSdtwoPsdToSdtwo")

;; (define eterm (proof-to-extracted-term))
;; (define neterm (nt eterm))
;; (pp (rename-variables neterm))

;; [t]
;;  [if t
;;    ([w][if w RT LT])
;;    ([w][if w RR LL])
;;    ([w]MT)
;;    ([w][if w LT RT])
;;    ([w][if w LL RR])]

(add-sound "IntTimesSdtwoPsdToSdtwo")

;; (cp "IntTimesSdtwoPsdToSdtwoSound")

;; (pp "IntTimesSdtwoPsdToSdtwoSound")

;; all i,d,t^(
;;  SdtwoMR i t^ -> 
;;  all w^(
;;   PsdMR d w^ -> 
;;   SdtwoMR(i*d)
;;   ((Rec sdtwo=>boole=>sdtwo)t^([w^0](Rec boole=>sdtwo)w^0 RT LT)
;;    ([w^0](Rec boole=>sdtwo)w^0 RR LL)
;;    ([w^0](Rec boole=>sdtwo)w^0 MT MT)
;;    ([w^0](Rec boole=>sdtwo)w^0 LT RT)
;;    ([w^0](Rec boole=>sdtwo)w^0 LL RR)
;;    w^)))

(deanimate "IntTimesSdtwoPsdToSdtwo")

;; 4.  Doubled signed digits Dsd
;; =============================

(add-ids
 (list (list "Dsd" (make-arity (py "int")) "sd"))
 '("Dsd(IntPos(SZero 1))" "InitDsdTwo")
 '("Dsd IntZero" "InitDsdZero")
 '("Dsd(IntNeg(SZero 1))" "InitDsdMTwo"))

(add-mr-ids "Dsd")

;; EfDsd
(set-goal "allnc d^(F -> Dsd d^)")
(assume "d^" "Absurd")
(simp (pf "d^ eqd IntZero"))
(intro 1)
(use "EfEqD")
(use "Absurd")
;; Proof finished.
;; (cp)
(save "EfDsd")

;; ok, EfDsd has been added as a new theorem.
;; ok, program constant cEfDsd: sd
;; of t-degree 1 added

(animate "EfDsd")

;; ok, computation rule cEfDsd -> SdM added

;; (deanimate "EfDsd")
;; Leave it animated since the rhs is simple

;; DsdBound
(set-goal "allnc d(Dsd d -> abs d<=2)")
(assume "d" "Dsdd")
(elim "Dsdd")
(use "Truth")
(use "Truth")
(use "Truth")
;; Proof finished.
;; (cp)
(save "DsdBound")

;; DsdUMinus
(set-goal "allnc d(Dsd d -> Dsd(~d))")
(assume "d" "Dsdd")
(elim "Dsdd")
(intro 2)
(intro 1)
(intro 0)
;; Proof finished.
;; (cp)
(save "DsdUMinus")

(add-sound "DsdUMinus")

;; (cp "DsdUMinusSound")

;; (pp "DsdUMinusSound")

;; all d,s^(DsdMR d s^ -> DsdMR(~d)((Rec sd=>sd)s^ SdL SdM SdR))

;; (display-pconst "cDsdUMinus")

;; cDsdUMinus
;;   comprules
;; 0	cDsdUMinus	[s][if s SdL SdM SdR]

(deanimate "DsdUMinus")

;; IntPlusPsdToDSd
(set-goal "allnc d,e(Psd d -> Psd e -> Dsd(d+e))")
(assume "d" "e" "Psdd" "Psde")
(elim "Psdd")
(elim "Psde")
(simp (pf "IntPlus 1 1=2*IntPos 1"))
(intro 0)
(use "Truth")
(intro 1)
(elim "Psde")
(intro 1)
(simp (pf "IntPlus (IntN 1) (IntN 1)=2*(IntN 1)"))
(intro 2)
(use "Truth")
;; Proof finished.
;; (cp)
(save "IntPlusPsdToDsd")

;; ok, IntPlusPsdToDsd has been added as a new theorem.
;; ok, program constant cIntPlusPsdToDsd: boole=>boole=>sd
;; of t-degree 1 added

;; (animate "IntPlusPsdToDsd")

;; (display-pconst "cIntPlusPsdToDsd")

;; cIntPlusPsdToDsd
;;   comprules
;; 0	cIntPlusPsdToDsd
;; [w0,w1][if w0 [if w1 SdR SdM] [if w1 SdM SdL]]

;; (deanimate "IntPlusPsdToDsd")

(add-program-constant "IntHalf" (py "int=>int"))
(add-computation-rules
 "IntHalf (IntPos p)"   "IntPos (PosHalf p)"
 "IntHalf  IntZero"     "IntZero"
 "IntHalf (IntNeg p)" "IntNeg (PosHalf p)")

;; IntHalfTotal
(set-totality-goal "IntHalf")
(use "AllTotalElim")
(cases)
(assume "p")
(ng #t)
(use "IntTotalVar")
(ng #t)
(intro 1)
(assume "p")
(ng #t)
(use "IntTotalVar")
;; Proof finished.
;; (cp)
(save-totality)

;; IntHalfDoubleId
(set-goal "all k(IntHalf(2*k)=k)")
(cases)
(cases)
(ng #t)
(use "Truth")
(assume "p")
(ng #t)
(use "Truth")
(assume "p")
(ng #t)
(use "Truth")
(ng #t)
(use "Truth")
(assume "p")
(ng #t)
(use "Truth")
;; Proof finished.
;; (cp)
(save "IntHalfDoubleId")

;; IntHalfDsdToSd
(set-goal "allnc d(Dsd d -> Sd(IntHalf d) andl d=2*(IntHalf d))")
(assume "d" "Dsdd")
(elim "Dsdd")
(ng #t)
(split)
(intro 0)
(use "Truth")
(split)
(intro 1)
(use "Truth")
(split)
(ng #t)
(intro 2)
(use "Truth")
;; Proof finished.
;; (cp)
(save "IntHalfDsdToSd")

;; ok, IntHalfDsdToSd has been added as a new theorem.
;; ok, program constant cIntHalfDsdToSd: sd=>sd
;; of t-degree 1 added

(add-sound "IntHalfDsdToSd")

;; (cp "IntHalfDsdToSd")

;; (pp "IntHalfDsdToSd")

;; allnc d(Dsd d -> Sd(IntHalf d) andl d=2*IntHalf d)

;; (display-pconst "cIntHalfDsdToSd")

;; cIntHalfDsdToSd
;;   comprules
;; 0	cIntHalfDsdToSd	[s]s

;; (deanimate "IntHalfDsdToSd")
;; Leave it animated since the rhs is simple

;; IntPlusPsdToEq
(set-goal "allnc d,e,d0(Psd d -> Psd e -> Psd d0 -> 2*d0=d+e -> d=d0)")
(assume "d" "e" "d0")
(elim)
(elim)
(elim)
(strip)
(auto)
(elim)
(strip)
(auto)
(elim)
(elim)
(strip)
(auto)
(elim)
(strip)
(auto)
;; Proof finished.
;; (cp)
(save "IntPlusPsdToEq")

;; SdToSdtwo
(set-goal "allnc d(Sd d -> Sdtwo d)")
(assume "d")
(elim)
(intro 0)
(intro 2)
(intro 3)
;; Proof finished.
;; (cp)
(save "SdToSdtwo")

;; ok, SdToSdtwo has been added as a new theorem.
;; ok, program constant cSdToSdtwo: sd=>sdtwo
;; of t-degree 1 added

(add-sound "SdToSdtwo")

;; (cp "SdToSdtwoSound")

;; (pp "SdToSdtwoSound")

;; all d,s^(SdMR d s^ -> SdtwoMR d((Rec sd=>sdtwo)s^ RT MT LT))

;; (display-pconst "cSdToSdtwo")

;; cSdToSdtwo
;;   comprules
;; 0	cSdToSdtwo	[s][if s RT MT LT]

(deanimate "SdToSdtwo")

;; IntPlusSdToDsdPsd
(set-goal "allnc d,e(Sd d -> Sd e -> Dsd(d+e) ori Psd(d+e))")
(assume "d" "e" "Sdd" "Sde")
(elim "Sdd")
(elim "Sde")
(intro 0)
(ng #t)
(intro 0)
(intro 1)
(intro 0)
(intro 0)
(intro 1)
(elim "Sde")
(intro 1)
(intro 0)
(intro 0)
(intro 1)
(intro 1)
(intro 1)
(elim "Sde")
(intro 0)
(intro 1)
(intro 1)
(intro 1)
(intro 0)
(intro 2)
;; Proof finished.
;; (cp)
(save "IntPlusSdToDsdPsd")

(add-sound "IntPlusSdToDsdPsd")

;; (cp "IntPlusSdToDsdPsdSound")

;; (pp "IntPlusSdToDsdPsdSound")

;; all d,e,s^(
;;  SdMR d s^ -> 
;;  all s^0(
;;   SdMR e s^0 -> 
;;   (OrDMR (cterm (s^1) DsdMR(d+e)s^1) (cterm (w^) PsdMR(d+e)w^))
;;   ((Rec sd=>sd ysum boole)s^
;;    ((Rec sd=>sd ysum boole)s^0((InL sd boole)SdR)((InR boole sd)True)
;;     ((InL sd boole)SdM))
;;    ((Rec sd=>sd ysum boole)s^0((InR boole sd)True)((InL sd boole)SdM)
;;     ((InR boole sd)False))
;;    ((Rec sd=>sd ysum boole)s^0((InL sd boole)SdM)((InR boole sd)False)
;;     ((InL sd boole)SdL)))))

;; (display-pconst "cIntPlusSdToDsdPsd")

;; cIntPlusSdToDsdPsd
;;   comprules
;; 0	cIntPlusSdToDsdPsd
;; [s,s0]
;;  [if s
;;    [if s0 ((InL sd boole)SdR) ((InR boole sd)True) ((InL sd boole)SdM)]
;;    [if s0 ((InR boole sd)True) ((InL sd boole)SdM) ((InR boole sd)False)]
;;    [if s0 ((InL sd boole)SdM) ((InR boole sd)False) ((InL sd boole)SdL)]]

(deanimate "IntPlusSdToDsdPsd")

;; 5.  Further properties of Psd
;; =============================

;; RealTimesPsdPsd
(set-goal "all d,x(Real x -> Psd d -> x*d*d===x)")
(assert "all d,x(Psd d -> x*d*d=+=x)")
(assume "d")
(cases)
(assume "as" "M" "Psdd")
(elim "Psdd")
;; 5,6
(use "RealEqSIntro")
(assume "n")
(ng)
(use "Truth")
;; 6
(use "RealEqSIntro")
(assume "n")
(ng)
(use "Truth")
;; Assertion proved.
(assume "RealTimesPsdPsdEqS" "d" "x" "Rx" "Psdd")
(use "RealEqSToEq")
(autoreal)
(use "RealTimesPsdPsdEqS")
(use "Psdd")
;; Proof finished.
;; (cp)
(save "RealTimesPsdPsd")

;; IntPlusPsdToSdtwo
(set-goal "allnc d,e(Psd d -> Psd e -> Sdtwo(d+e))")
(assume "d" "e")
(elim)
(elim)
(use "InitSdtwoRR")
(use "InitSdtwoMT")
(elim)
(use "InitSdtwoMT")
(use "InitSdtwoLL")
;; Proof finished.
;; (cp)
(save "IntPlusPsdToSdtwo")

;; ok, IntPlusPsdToSdtwo has been added as a new theorem.
;; ok, program constant cIntPlusPsdToSdtwo: boole=>boole=>sdtwo
;; of t-degree 1 added

(add-sound "IntPlusPsdToSdtwo")

;; (cp "IntPlusPsdToSdtwoSound")

;; (pp "IntPlusPsdToSdtwoSound")

;; all d,e,w^(
;;  PsdMR d w^ -> 
;;  all w^0(
;;   PsdMR e w^0 -> 
;;   SdtwoMR(d+e)
;;   ((Rec boole=>boole=>sdtwo)w^([w^1](Rec boole=>sdtwo)w^1 RR MT)
;;    ([w^1](Rec boole=>sdtwo)w^1 MT LL)
;;    w^0)))

;; (display-pconst "cIntPlusPsdToSdtwo")

;; cIntPlusPsdToSdtwo
;;   comprules
;; 0	cIntPlusPsdToSdtwo
;; [w,w72501][if w (([w0][if w0 RR MT])w72501) (([w0][if w0 MT LL])w72501)]

(deanimate "IntPlusPsdToSdtwo")

;; IntTimesPsdToPsd
(set-goal "allnc d,e(Psd d -> Psd e -> Psd(d*e))")
(assume "d" "e")
(elim)
(elim)
(use "InitPsdTrue")
(use "InitPsdFalse")
(elim)
(use "InitPsdFalse")
(use "InitPsdTrue")
;; Proof finished.
;; (cp)
(save "IntTimesPsdToPsd")

;; ok, IntTimesPsdToPsd has been added as a new theorem.
;; ok, program constant cIntTimesPsdToPsd: boole=>boole=>boole
;; of t-degree 1 added

(add-sound "IntTimesPsdToPsd")

;; (cp "IntTimesPsdToPsdSound")

;; (pp "IntTimesPsdToPsdSound")

;; all d,e,w^(
;;  PsdMR d w^ -> 
;;  all w^0(
;;   PsdMR e w^0 -> 
;;   PsdMR(d*e)
;;   ((Rec boole=>boole=>boole)w^([w^1](Rec boole=>boole)w^1 True False)
;;    ([w^1](Rec boole=>boole)w^1 False True)
;;    w^0)))

(display-pconst "cIntTimesPsdToPsd")

;; cIntTimesPsdToPsd
;;   comprules
;; 0	cIntTimesPsdToPsd
;; [w,w72573][if w (([w0]w0)w72573) (([w0][if w0 False True])w72573)]

(deanimate "IntTimesPsdToPsd")


