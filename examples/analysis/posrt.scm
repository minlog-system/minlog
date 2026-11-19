;; 2016-11-19.  analysis/posrt.scm
;; New file written by Katharina Wendler

#|
(load "~/git/minlog/init.scm")
(set! COMMENT-FLAG #f)
(libload "nat.scm")
(libload "list.scm")
(libload "pos.scm")
(libload "int.scm")
(libload "rat.scm")
(libload "rea.scm")
(remove-var-name "k" "i" "j" "ml" "ij")
;; natpair.scm uses k,i,j as nat variables and ml, ij as pair variable
(libload "natpair.scm")
(libload "rsum.scm")
(libload "rseq.scm")
(set! COMMENT-FLAG #t)
|#

(display "loading posrt.scm ...") (newline)

;; Heron approximation of the root of a positive real from above and
;; below.  Based on wendler/posrt.scm

;; In this file, we want to construct the square root of positive
;; numbers via the Heron method.  Later on, we will use this
;; definition to further define the square root for rational as well
;; as real numbers.

;; Using the Heron method, we get for a positive number p two sequences which
;; are recursively defined:
;;                            a_0 := p
;;                        a_(n+1) := (1#2)*(a_n+p*(RatUDiv a_n))
;; and
;;                            b_n := p*(RatUDiv a_n)
;;
;; We will now implement these sequences and prove several properties for a_n:
;;
;; For all n,m:
;;  -  0<a_n                          RatLtZeroPosRtR
;;  -  0<=a_(n+1)*a_(n+1)-p           PosRtRApproxLb
;;  -  p<=a_(n+1)*a_(n+1)             PosRtRApproxLbCor
;;  -  a_(n+1)<=a_n                   PosRtRDecrSucc
;;  -  if n<=m:  a_m<=a_n             PosRtRDecr
;;  -  1<=a_n                         RatLeOnePosRtR
;;  -  a_n<=p                         PosRtRLeId

(add-program-constant "PosRtR" (py "pos=>nat=>rat"))
(add-computation-rules
 "PosRtR p Zero" "p"
 "PosRtR p (Succ n)" "([b](b+p*RatUDiv b)*(1#2))(PosRtR p n)")

;; PosRtRTotal
(set-totality-goal "PosRtR")
(fold-alltotal)
(assume "p")
(fold-alltotal)
(ind)
(use "TotalVar")
(assume "n" "IH")
(simp "PosRtR1CompRule")
(ng #t)
(use "RatTimesTotal")
(use "RatPlusTotal")
(use "IH")
(use "RatTimesTotal")
(use "TotalVar")
(use "RatUDivTotal")
(use "IH")
(use "TotalVar")
;; Proof finished
;; (cp)
(save-totality)

;; RatLtZeroPosRtR
(set-goal "all p,n 0<PosRtR p n")
(assume "p")
(ind)
(use "Truth")
(assume "n" "IH")
(ng #t)
(use "RatLtZeroTimes")
(use "RatLtZeroPlus")
(use "IH")
(use "RatLtZeroTimes")
(use "Truth")
(use "RatLtZeroUDiv")
(use "IH")
(use "Truth")
;; Proof finished.
;; (cp)
(save "RatLtZeroPosRtR")

;; PosRtRDefSucc
(set-goal "all p,n PosRtR p(Succ n)eqd(PosRtR p n+p*RatUDiv(PosRtR p n))*(1#2)")
(assume "p" "n")
(ng #t)
(use "InitEqD")
;; Proof finished.
;; (cp)
(save "PosRtRDefSucc")

;; PosRtRApproxLbAux
(set-goal "all b,c (b+c)*(1#2)*(b+c)*(1#2)+ ~(b*c)==(b+ ~c)*(b+ ~c)*(1#4)")
(assume "b" "c")
(use "RatEqvTrans" (pt "(b+c)*(b+c)*(1#4)+ ~(b*c)"))
(ng #t) 
(simp "<-" "RatTimesAssoc")
(simp "<-" "RatTimesAssoc")
(simp "<-" "RatTimesAssoc")
(use "RatTimesCompat")
(use "Truth")
(simp "RatTimesComm")
(simp "<-" "RatTimesAssoc")
(use "RatTimesCompat")
(use "Truth")
(use "Truth")
;; ?^4:(b+c)*(b+c)*(1#4)+ ~(b*c)==(b+ ~c)*(b+ ~c)*(1#4)
(simprat "RatSqPlus")
(simprat "RatSqPlus")
(simprat "RatTimesPlusDistrLeft")
(simprat "RatTimesPlusDistrLeft")
(simprat "RatTimesPlusDistrLeft")
(simprat "RatTimesPlusDistrLeft")
(simp "RatTimesUMinusId")
(simp (pf "c* ~c= ~c*c"))
(simp "RatTimesUMinusId")
(simp "RatTimesUMinusId")
(simp "RatTimesUMinusId")
(simprat  "RatUMinusUMinus")
(simp "RatPlusComm")
(ng #t)
(simp "RatPlusComm")
(simp "RatPlusAssoc")
(simp "RatEqvSym")
(use "Truth")
(simp "RatPlusComm")
(use "RatPlusCompat")
(ng #t)
(assert "2*b*c*(1#4)==b*c*(1#2)")
(simp "RatTimesComm")
(simp "RatTimesAssoc")
(simp "RatTimesAssoc")
(ng #t)
(simp "<-" "RatTimesAssoc")
(simp "RatTimesComm")
(use "Truth")
(assume "Eq")
(simprat "Eq")
(assert "~(b*c) = b*c* ~1")
(use "Truth")
(assume "Eq1")
(simp "Eq1")
(simprat "<-" "RatTimesPlusDistr")
(ng #t)
(use "Truth")
(use "Truth")
(use "RatTimesComm")
;; Proof finished.
;; (cp)
(save "PosRtRApproxLbAux")

;; PosRtRApproxLb
(set-goal "all p,n 0<=PosRtR p(Succ n)*PosRtR p(Succ n)+ ~p")
(assume "p" "n")
(defnc "b" "PosRtR p n")
(defnc "c" "p*RatUDiv b")

(assert "0<b")
(simp "bDef")
(use "RatLtZeroPosRtR")
(assume "0<b")

(assert "0<c")
(simp "cDef")
(use "RatLtZeroTimes")
(use "Truth")
(use "RatLtZeroUDiv")
(use "0<b")
(assume "0<c")

(assert "p==b*c")
(simp "cDef")
(simp "bDef")
(simp "RatTimesComm")
(simp "<-" "RatTimesAssoc")
(simprat (pf "RatUDiv(PosRtR p n)*PosRtR p n==1"))
(use "Truth")
(simp "RatTimesComm")
(use "RatTimesUDivR")
(simp "<-" "bDef")
(simp "RatAbsId")
(use "0<b")
(use "RatLtToLe")
(use "0<b")
(assume "p==b*c")
;; ?^42:0<=PosRtR p(Succ n)*PosRtR p(Succ n)+ ~p
(simprat (pf "~p== ~(b*c)"))
(ng #t)
(simp "<-" "bDef")
(simp "<-" "cDef")
(simprat "PosRtRApproxLbAux")
(use "RatLeZeroTimes")
(use "RatLeZeroSquare" (pt "b+ ~c"))
(use "Truth")
(simp (pf "~p = RatUMinus p"))
(simp "RatEqvUMinusInj")
(use "p==b*c")
(use "Truth")
;; Proof finished
;; (cp)
(save "PosRtRApproxLb")

;; PosRtRApproxLbCor
(set-goal "all p,n p<=PosRtR p n*PosRtR p n")
(assume "p")
(cases)
(ng #t)
(use "PosLePosSq")
;; Case Succ n
(assume "n")
(simprat "<-" "RatUMinusUMinus")
(use "RatZeroLePlusToUMinusLe")
(use "PosRtRApproxLb")
;; Proof finished.
;; (cp)
(save "PosRtRApproxLbCor")

;; PosRtRDecrSucc
(set-goal "all p,n PosRtR p (Succ n)<=PosRtR p n")
(assume "p")
(ind)
(ng #t)
(simp "SZeroPosPlus")
(ng #t)
(use "PosLePosSq")

(assume "n" "IH")
(defnc "b" "PosRtR p (Succ n)")
(simp "PosRtR1CompRule")
(simp "<-" "bDef")
(ng #t)
(use "RatLeTrans" (pt "(b+ (b*b)*RatUDiv b)*(1#2)"))
(use "RatLeMonTimes")
(use "Truth")
(use "RatLeMonPlus")
(use "Truth")
(use "RatLeMonTimes")
(use "RatLtToLe")
(use "RatLtZeroUDiv")
(simp "bDef")
(use "RatLtZeroPosRtR")
(simp "bDef")
(use "PosRtRApproxLbCor")
(simp "<-" "RatTimesAssoc")
(simprat "RatTimesUDivR")
(ng #t)
(simprat "RatTimesPlusDistrLeft")
(simprat "<-" "RatTimesPlusDistr")
(ng #t)
(use "Truth")
(simp "RatAbsId")
(simp "bDef")
(use "RatLtZeroPosRtR")
(use "RatLtToLe")
(simp "bDef")
(use "RatLtZeroPosRtR")
;; Proof finished.
;; (cp)
(save "PosRtRDecrSucc")

;; PosRtRDecr
(set-goal "all p,m,n(n<=m -> PosRtR p m<=PosRtR p n)")
(assume "p")
(ind)
(cases)
(strip)
(ng #t)
(use "Truth")
;; m=0, n= Succ
(assume "n" "Absurd")
(use "EfAtom")
(use "Absurd")
;; Ind. step
(assume "m" "IH" "n" "n<=Sm")
(cases (pt "n=Succ m"))
(assume "n=Sm")
(simp "n=Sm")
(use "Truth")
(assume "n!=Sm")
(inst-with-to "NatLeNotEqToLt" (pt "n") (pt "Succ m") "n<=Sm" "n!=Sm" "n<Sm")
(use "RatLeTrans" (pt "PosRtR p m"))
(use "PosRtRDecrSucc")
(use "IH")
(use "NatLtSuccToLe")
(use "n<Sm")
;; Proof finished.
;; (cp)
(save "PosRtRDecr")

;; RatLeOnePosRtRSucc
(set-goal "all p,n 1<=(PosRtR p n+p*RatUDiv(PosRtR p n))*(1#2)")
(assume "p")
(ind)
;; 3,4
(ng #t)
(simp "SZeroPosPlus")
(ng #t)
(use "PosLePosSq")
;; 4
(assume "n" "IH")
(defnc "b" "PosRtR p(Succ n)")
(simp "<-" "bDef")
(use "RatLeTrans" (pt "(b+ p*RatUDiv p)*(1#2)"))
(simprat "RatTimesUDivR")
(use "RatLeTrans" (pt "(1+1)*(1#2)"))
(ng #t)
(use "Truth")
(use "RatLeMonTimes")
(use "Truth")
(simp (pf "1+1=RatPlus 1 1"))
(use "RatLeMonPlus")
(simp "bDef")
(use "IH")
(use "Truth")
(use "Truth")
(use "Truth")
;; ?^18:(b+p*RatUDiv p)*(1#2)<=(b+p*RatUDiv b)*(1#2)
(use "RatLeMonTimes")
(use "Truth")
(use "RatLeMonPlus")
(use "Truth")
(use "RatLeMonTimesR")
(use "Truth")
(use "RatLeUDivUDiv")
(simp "bDef")
(use "RatLtZeroPosRtR")
(simp "bDef")
(assert "Zero<=Succ n")
(use "Truth")
(assume "0<=Sn")
(inst-with-to "PosRtRDecr" (pt "p") (pt "Succ n") (pt "Zero") "0<=Sn" "Hyp")
(use "Hyp")
;; Proof finished.
;; (cp)
(save "RatLeOnePosRtRSucc")

;; RatLeOnePosRtR
(set-goal "all p,n 1<=PosRtR p n")
(assume "p")
(cases)
(use "Truth")
(assume "n")
(use "RatLeOnePosRtRSucc")
;; Proof finished.
;; (cp)
(save "RatLeOnePosRtR")

;; PosRtRLeId
(set-goal "all p,n PosRtR p n<=p")
(assume "p")
(ind)
;; 3,4
(use "Truth")
;; 4
(assume "n" "IH")
(ng #t)
(use "RatLeTrans" (pt "(p+ p*RatUDiv 1)*(1#2)"))
(use "RatLeMonTimes")
(use "Truth")
(use "RatLeMonPlus")
(use "IH")
(use "RatLeMonTimesR")
(use "Truth")
(use "RatLeUDivUDiv")
(use "Truth")
(use "RatLeOnePosRtR")
(ng #t)
(simp "SZeroPosPlus")
(use "Truth")
;; Proof finished.
;; (cp)
(save "PosRtRLeId")

;; Next, we will add the definition of the other sequence b_n given
;; via the Heron method.

(add-program-constant "PosRtL" (py "pos=>nat=>rat"))
(add-computation-rules "PosRtL p n" "p*RatUDiv(PosRtR p n)")

;; PosRtLTotal
(set-totality-goal "PosRtL")
(fold-alltotal)
(assume "p")
(fold-alltotal)
(assume "n")
(simp "PosRtL0CompRule")
(use "RatTimesTotal")
(use "TotalVar")
(use "RatUDivTotal")
(use "PosRtRTotal")
(use "TotalVar")
(use "TotalVar")
;; Proof finished.
;; (cp)
(save-totality)

;; We will also show several properties concerning b_n as well as
;; relations between a_n and b_n:
;;
;; For all n,m:
;;   -  0<b_n                           RatLtZeroPosRtL
;;   -  b_n<=b_(n+1)                    PosRtLIncrSucc
;;   -  if n<=m: b_n<=b_m               PosRtLIncr
;;   -  b_n*b_n<=p                      PosRtLApproxUbCor
;; and
;;   -  b_n<=a_n                        PosRtLeLR
;;   -  b_n<=a_m                        PosRtLeLRCor
;;   -  a_n-b_n<=(PosS p#2**n)          PosRtRLDiff
;;
;; Note, we also show for p,q if p<=q, then for all n:
;;   - PosRtR p n<=PosRtR q n           PosRtRIncrMon
;;   - PosRtR p n<PosRtR q n  if p<q    PosRtRIncrStMon
;;   - PosRtR p n<=PosRtR q n -> p<=q   PosRtRLeToLeId
;;   - PosRtL p n<=PosRtL q n           PosRtLIncrMon
;;   - (1#2**(Succ n))<=PosRtR q n+ ~ PosRtR p n  PosRtRLUMinusDiff

;; RatLtZeroPosRtL
(set-goal "all p,n 0<PosRtL p n")
(assume "p" "n")
(simp "PosRtL0CompRule")
(use "RatLtZeroTimes")
(use "Truth")
(use "RatLtZeroUDiv")
(use "RatLtZeroPosRtR")
;; Proof finished.
;; (cp)
(save "RatLtZeroPosRtL")

;; PosRtLIncrSucc
(set-goal "all p,n PosRtL p n<=PosRtL p(Succ n)")
(assume "p" "n")
(simp "PosRtL0CompRule")
(simp "PosRtL0CompRule")
(use "RatLeMonTimesR")
(use "Truth")
(use "RatLeUDivUDiv")
(use "RatLtZeroPosRtR")
(use "PosRtRDecrSucc")
;; Proof finished.
;; (cp)
(save "PosRtLIncrSucc")

;; PosRtLIncr
(set-goal "all p,m,n(n<=m -> PosRtL p n<=PosRtL p m)")
(assume "p" "m" "n" "n<=m")
(simp "PosRtL0CompRule")
(simp "PosRtL0CompRule")
(use "RatLeMonTimesR")
(use "Truth")
(use "RatLeUDivUDiv")
(use "RatLtZeroPosRtR")
(use "PosRtRDecr")
(use "n<=m")
;; Proof finished.
;; (cp)
(save "PosRtLIncr")

;; PosRtLApproxUbCor
(set-goal "all p,n PosRtL p n*PosRtL p n<=p")
(assume "p" "n")
(simp "PosRtL0CompRule")
(simp "PosRtL0CompRule")

(assert "p*RatUDiv(PosRtR p n)*(p*RatUDiv(PosRtR p n))==
         p*p*RatUDiv(PosRtR p n)*RatUDiv(PosRtR p n)")
(ng #t)
(use "RatTimesCompat")
(simp "<-" "RatTimesAssoc")
(simp "RatTimesComm")
(simp "<-" "RatTimesAssoc")
(simp "RatTimesComm")
(use "RatTimesCompat")
(use "Truth")
(use "Truth")
(use "Truth")
(assume "Hyp")
(simprat "Hyp")
(simp "<-" "RatTimesAssoc")
(simprat "<-" "RatUDivTimes")
(use "RatLeTrans" (pt "p*p*RatUDiv p"))
(use "RatLeMonTimesR")
(use "Truth")
(use "RatLeUDivUDiv")
(use "Truth")
(use "PosRtRApproxLbCor")
(ng #t)
(use "Truth")
;; Proof finished.
;; (cp)
(save "PosRtLApproxUbCor")

;; PosRtLeLR
(set-goal "all p,n PosRtL p n<=PosRtR p n")
(assume "p" "n")
(simp "PosRtL0CompRule")
(use "RatLeTimesCancelR" (pt "PosRtR p n"))
(use "RatLtZeroPosRtR")
(simp "<-" "RatTimesAssoc")
(simprat (pf "RatUDiv(PosRtR p n)*PosRtR p n==1"))
(use "PosRtRApproxLbCor")
(simp "RatTimesComm")
(use "RatTimesUDivR")
(simp "RatAbsId")
(use "RatLtZeroPosRtR")
(use "RatLtToLe")
(use "RatLtZeroPosRtR")
;; Proof finished.
;; (cp)
(save "PosRtLeLR")

;; PosRtLeLRCor
(set-goal "all p,n,m PosRtL p n<=PosRtR p m")
(assume "p" "n" "m")
(cases (pt "n<=m"))
;; Case n<=m
(assume "n<=m")
(use "RatLeTrans" (pt "PosRtL p m")) 
(use "PosRtLIncr")
(use "n<=m")
(use "PosRtLeLR")
;; Case m<=n
(assume "n!<=m")
(use "RatLeTrans" (pt "PosRtR p n"))
(use "PosRtLeLR")
(use "PosRtRDecr")
(use "NatLtToLe")
(use "NatNotLeToLt")
(use "n!<=m")
;; Proof finished.
;; (cp)
(save "PosRtLeLRCor")

;; PosRtRLDiff
(set-goal "all p,n PosRtR p n+ ~(PosRtL p n)<=(PosS p#2**n)")
(assume "p")
(ind)
;; 3,4
(simp "PosRtL0CompRule")
(simp "PosRtR0CompRule")
(simprat "RatTimesUDivR")
(ng #t)
(cases (pt "p=1"))
(strip)
(ng #t)
(use "Truth")
(strip)
(ng #t)
(simp "PosMinusOnePred")
(use "PosLeTrans" (pt "p"))
(use "PosLePred")
(use "Truth")
(use "Truth")
;; 4
(assume "n" "IH")
(use "RatLeTrans" (pt "PosRtR p(Succ n)+ ~(PosRtL p n)"))
(use "RatLeMonPlus")
(use "Truth")
(simp "RatLeUMinus")
(use "PosRtLIncrSucc")
;; ?^21:PosRtR p(Succ n)+ ~(PosRtL p n)<=(PosS p#2**Succ n)
(ng #t)
(simp "<-" "PosRtL0CompRule")
(simprat "RatTimesPlusDistrLeft")
(simp "<-" "RatPlusAssoc")
(simprat (pf "PosRtL p n*(1#2)+ ~(PosRtL p n)== ~(PosRtL p n)*(1#2)"))
(simprat "<-" "RatTimesPlusDistrLeft")
(use "RatLeTrans" (pt "(PosS p#2**n)*(1#2)"))
(use "RatLeMonTimes")
(use "Truth")
(use "IH")
(ng #t)
(use "Truth")
;; ?^30:PosRtL p n*(1#2)+ ~(PosRtL p n)== ~(PosRtL p n)*(1#2)
(defnc "b" "PosRtL p n")
(simp "<-" "bDef")
(simp (pf "~b =b* ~1"))
(simprat "<-" "RatTimesPlusDistr")
(ng #t)
(use "Truth")
(use "Truth")
;; Proof finished.
;; (cp)
(save "PosRtRLDiff")

;; Since we later on want to prove some inequalities concerning the
;; square root, we will show these first for a_n:

;; PosRtRIncrMon
(set-goal "all p,q,n(p<=q -> PosRtR p n<=PosRtR q n)")
(assume "p" "q")
(ind)
;; 3,4
(assume "p<=q")
(use "p<=q")
;; 4
(assume "n" "IH" "p<=q")
(ng #t)
(defnc "a" "PosRtR p n")
(defnc "b" "PosRtR q n")
(simp "<-" "aDef")
(simp "<-" "bDef")

(assert "a<=b")
(simp "aDef")
(simp "bDef")
(use "IH")
(use "p<=q")
(assume "a<=b")

(simprat "<-" "RatUMinusUMinus")
(simp "<-" "RatZeroLePlusEqUMinusLe")
(simprat (pf "b+q*RatUDiv b+ ~(a+p*RatUDiv a)==
              (b+ ~a)*1+(q*RatUDiv b+ ~(p*RatUDiv a))"))
;; ?^32:0<=(b+ ~a)*1+(q*RatUDiv b+ ~(p*RatUDiv a))
(assert "q*RatUDiv b+ ~(p*RatUDiv a)==
         (q+ ~p)*RatUDiv b+(b+ ~a)*(p* ~(RatUDiv (b*a)))")
(simprat "RatUDivTimes")
(simprat "RatTimesPlusDistrLeft")
(simp (pf "q+ ~p=RatPlus q (~p)"))
(simprat "RatTimesPlusDistrLeft")
(ng #t)
(simprat (pf "b*p*RatUDiv b==p"))
(simp "<-" "RatTimesAssoc")
(simp "<-" "RatTimesAssoc")
(simp-with "RatTimesComm" (pt "a") (pt "p*(RatUDiv b*RatUDiv a)"))
(simp "RatTimesAssoc")
(simp "<-" "RatTimesAssoc")
(simp-with "RatTimesComm" (pt "RatUDiv a") (pt "a"))
(simprat "RatTimesUDivR")
(simp "<-" "RatPlusAssoc")
(simp "<-" "RatPlusAssoc")
(simp-with "RatPlusAssoc"
 (pt "~(p*RatUDiv b)") (pt "~(p*RatUDiv a)") (pt "(p*RatUDiv b*1)"))
(simp-with "RatPlusComm" (pt "~(p*RatUDiv b)") (pt "~(p*RatUDiv a)"))
(ng #t)
(simp "<-" "RatPlusAssoc")
(simp-with "RatPlusComm" (pt "~(p*RatUDiv b)") (pt "(p*RatUDiv b)"))
(simprat (pf "p*RatUDiv b+ ~(p*RatUDiv b)==0"))
(use "Truth")
(use "Truth")
(simp "RatAbsId")
(simp "aDef")
(use "RatLtZeroPosRtR")
(use "RatLtToLe")
(simp "aDef")
(use "RatLtZeroPosRtR")
(simp "<-" "RatTimesAssoc")
(simp "RatTimesComm")
(simp "<-" "RatTimesAssoc")
(simp-with "RatTimesComm" (pt "RatUDiv b") (pt "b"))
(simprat "RatTimesUDivR")
(use "Truth")
(simp "RatAbsId")
(simp "bDef")
(use "RatLtZeroPosRtR")
(use "RatLtToLe")
(simp "bDef")
(use "RatLtZeroPosRtR")
(use "Truth")
;; Assertion proved
(assume "Hyp")
(simprat "Hyp")
(simp "RatPlusComm")
(simp "<-" "RatPlusAssoc")
(simprat "<-" "RatTimesPlusDistr")
(simp (pf "0=RatPlus 0 0"))
(use "RatLeMonPlus")
;; ?^84:0<=(q+ ~p)*RatUDiv b
(use "RatLeZeroTimes")
(simp (pf "q+ ~p=RatPlus q(~p)"))
(use "RatUMinusLeToZeroLePlus")
(ng #t)
(use "p<=q")
(use "Truth")
(use "RatLtToLe")
(use "RatLtZeroUDiv")
(simp "bDef")
(use "RatLtZeroPosRtR")
(use "RatLeZeroTimes")
(use "RatLeToZeroLeUMinus")
(use "a<=b")
(simp "RatTimesComm")
(simp "RatPlusComm")
(ng #t)
(use "RatLeToZeroLeUMinus")
(use "RatLeTimesCancelL" (pt "b*a"))
(use "RatLtZeroTimes")
(simp "bDef")
(use "RatLtZeroPosRtR")
(simp "aDef")
(use "RatLtZeroPosRtR")
(ng #t)
(simprat "RatTimesUDivR")
(use "RatLeTrans" (pt "a*a"))
(ng #t)
(simp "aDef")
(use "PosRtRApproxLbCor")
(use "RatLeMonTimes")
(use "RatLtToLe")
(simp "aDef")
(use "RatLtZeroPosRtR")
(use "a<=b")
(assert "0<b*a")
(use "RatLtZeroTimes")
(simp "bDef")
(use "RatLtZeroPosRtR")
(simp "aDef")
(use "RatLtZeroPosRtR")
(assume "0<b*a")
(simp "RatAbsId")
(use "0<b*a")
(use "RatLtToLe")
(use "0<b*a")
(use "Truth")
;; ?^33:b+q*RatUDiv b+ ~(a+p*RatUDiv a)==(b+ ~a)*1+(q*RatUDiv b+ ~(p*RatUDiv a))
(ng #t)
(simp "<-" "RatPlusAssoc")
(simp "<-" "RatPlusAssoc")
(simp-with  "RatPlusComm" (pt "q*RatUDiv b") (pt "~a"))
(use "Truth")
;; Proof finished.
;; (cp)
(save "PosRtRIncrMon")

;; 2026-11-13.  Done up to this point.

;; PosRtRIncrStMon
(set-goal "all p,q(p<q -> all n PosRtR p n<PosRtR q n)")
(assume "p" "q" "p<q")
(ind)
;; 3,4
(ng #t)
(use "p<q")
;; 4
(assume "n" "IH")
(ng #t)
(defnc "a" "PosRtR p n")
(defnc "b" "PosRtR q n")
(simp "<-" "aDef")
(simp "<-" "bDef")

(assert "a<b")
(simp "aDef")
(simp "bDef")
(use "IH")
(assume "a<b")

(use "RatLtPlusCancelR" (pt "~(a+p*RatUDiv a)*(1#2)"))
(simprat (pf "(a+p*RatUDiv a)*(1#2)+ ~(a+p*RatUDiv a)*(1#2)==0"))
(simprat "<-" "RatTimesPlusDistrLeft")
(use "RatLtZeroTimes")
;; ?^33:0<b+q*RatUDiv b+ ~(a+p*RatUDiv a)
(simprat (pf "b+q*RatUDiv b+ ~(a+p*RatUDiv a)==
              (b+ ~a)*1+(q*RatUDiv b+ ~(p*RatUDiv a))"))
;; ?^35:0<(b+ ~a)*1+(q*RatUDiv b+ ~(p*RatUDiv a))
(assert
 "q*RatUDiv b+ ~(p*RatUDiv a)==(q+ ~p)*RatUDiv b+(b+ ~a)*(p* ~(RatUDiv (b*a)))")
(simprat "RatUDivTimes")
(simprat "RatTimesPlusDistrLeft")
(simp (pf "q+ ~p=RatPlus q (~p)"))
(simprat "RatTimesPlusDistrLeft")
(ng #t)
(simprat (pf "b*p*RatUDiv b==p"))
(simp "<-" "RatTimesAssoc")
(simp "<-" "RatTimesAssoc")
(simp-with "RatTimesComm" (pt "a") (pt "p*(RatUDiv b*RatUDiv a)"))
(simp "RatTimesAssoc")
(simp "<-" "RatTimesAssoc")
(simp-with "RatTimesComm" (pt "RatUDiv a") (pt "a"))
(simprat "RatTimesUDivR")
(simp "<-" "RatPlusAssoc")
(simp "<-" "RatPlusAssoc")
(simp-with "RatPlusAssoc"
 (pt "~(p*RatUDiv b)") (pt "~(p*RatUDiv a)") (pt "(p*RatUDiv b*1)"))
(simp-with "RatPlusComm" (pt "~(p*RatUDiv b)") (pt "~(p*RatUDiv a)"))
(ng #t)
(simp "<-" "RatPlusAssoc")
(simp-with "RatPlusComm" (pt "~(p*RatUDiv b)") (pt "(p*RatUDiv b)"))
(simprat (pf "p*RatUDiv b+ ~(p*RatUDiv b)==0"))
(use "Truth")
(use "Truth")
(simp "RatAbsId")
(simp "aDef")
(use "RatLtZeroPosRtR")
(use "RatLtToLe")
(simp "aDef")
(use "RatLtZeroPosRtR")
(simp "<-" "RatTimesAssoc")
(simp "RatTimesComm")
(simp "<-" "RatTimesAssoc")
(simp-with "RatTimesComm" (pt "RatUDiv b") (pt "b"))
(simprat "RatTimesUDivR")
(use "Truth")
(simp "RatAbsId")
(simp "bDef")
(use "RatLtZeroPosRtR")
(use "RatLtToLe")
(simp "bDef")
(use "RatLtZeroPosRtR")
;; 42
(use "Truth")
;; Assertion proved
(assume "Hyp")
(simprat "Hyp")
(drop "Hyp")
(simp "RatPlusComm")
(simp "<-" "RatPlusAssoc")
(simprat "<-" "RatTimesPlusDistr")
(use "RatLtLeTrans" (pt "(q+ ~p)*RatUDiv b"))
(use "RatLtZeroTimes")
(use "RatLtPlusCancelR" (pt "p"))
(simp (pf "RatPlus(q+ ~p)p=q+ ~p +p"))
(simp "<-" "IntPlusAssoc")
(simp-with "IntPlusComm" (pt "~p") (pt "p"))
(ng #t)
(use "p<q")
(ng #t)
(use "Truth")
(use "RatLtZeroUDiv")
(simp "bDef")
(use "RatLtZeroPosRtR")
;;?^87:(q+ ~p)*RatUDiv b<=(q+ ~p)*RatUDiv b+(b+ ~a)*(p* ~(RatUDiv(b*a))+1)
(simp (pf "(q+ ~p)*RatUDiv b=RatPlus ((q+ ~p)*RatUDiv b) 0"))
(use "RatLeMonPlus")
(use "Truth")
;;?^102:0<=(b+ ~a)*(p* ~(RatUDiv(b*a))+1)
(use "RatLeZeroTimes")
(use "RatUMinusLeToZeroLePlus")
(simprat "RatUMinusUMinus")
(use "RatLtToLe")
(use "a<b")
;;?^104:0<=p* ~(RatUDiv(b*a))+1 
(simp "RatTimesComm")
(simp "RatPlusComm")
(ng #t)
(use "RatLeToZeroLeUMinus")
(use "RatLeTimesCancelL" (pt "b*a"))
(use "RatLtZeroTimes")
(simp "bDef")
(use "RatLtZeroPosRtR")
(simp "aDef")
(use "RatLtZeroPosRtR")
(ng #t)
(simprat "RatTimesUDivR")
(use "RatLeTrans" (pt "a*a"))
(ng #t)
(simp "aDef")
(use "PosRtRApproxLbCor")
(use "RatLeMonTimes")
(use "RatLtToLe")
(simp "aDef")
(use "RatLtZeroPosRtR")
(use "RatLtToLe")
(use "a<b")
(assert "0<b*a")
(use "RatLtZeroTimes")
(simp "bDef")
(use "RatLtZeroPosRtR")
(simp "aDef")
(use "RatLtZeroPosRtR")
(assume "0<b*a")
(simp "RatAbsId")
(use "0<b*a")
(use "RatLtToLe")
(use "0<b*a")
(use "Truth")
;; ?^36:b+q*RatUDiv b+ ~(a+p*RatUDiv a)==(b+ ~a)*1+(q*RatUDiv b+ ~(p*RatUDiv a))
(ng #t)
(simp "<-" "RatPlusAssoc")
(simp "<-" "RatPlusAssoc")
(simp-with  "RatPlusComm" (pt "q*RatUDiv b") (pt "~a"))
(use "Truth")
(use "Truth")
(simp "RatTimesUMinusId")
(use "Truth")
;; Proof finished
;; (cp)
(save "PosRtRIncrStMon")

;; PosRtRLeToLeId
(set-goal "all p,q,n(PosRtR p n<=PosRtR q n -> p<=q)")
(assume "p" "q" "n" "RtLe")
(cases (pt "p<=q"))
(search)
(assume "p!<=q")
(inst-with-to "PosNotLeToLt" (pt "p") (pt "q") "p!<=q" "q<p")
(inst-with-to "PosRtRIncrStMon" (pt "q") (pt "p") "q<p" "HypLt")
(use "RatLeToNotLt" (pt "PosRtR p n") (pt "PosRtR q n"))
(use "RtLe")
(use "HypLt")
;; Proof finished.
;; (cp)
(save "PosRtRLeToLeId")

;; Before we can prove that PosRtL p n<=PosRtL q n for p<=q we need to
;; prove an auxiliary lemma:

;; PosRtLIncrMonAux
(set-goal "all p,q(p<=q -> all n 0<=q*PosRtR p(Succ n)+ ~p*PosRtR q(Succ n))")
(assume "p" "q" "p<=q")
(ind)
;; 3,4
;; n=Succ 0E=1
(simp "PosRtR1CompRule")
(simp "PosRtR1CompRule")
(simp "PosRtR0CompRule")
(simp "PosRtR0CompRule")
(simp (pf "([b](b+p*RatUDiv b)*(1#2))p=(p+p*RatUDiv p)*(1#2)"))
(simp (pf "([b](b+q*RatUDiv b)*(1#2))q=(q+q*RatUDiv q)*(1#2)"))
(simprat "RatTimesUDivR")
(simprat "RatTimesUDivR")
(simprat "RatTimesPlusDistrLeft")
(simprat "RatTimesPlusDistrLeft")
(simprat "RatTimesPlusDistr")
(simprat "RatTimesPlusDistr")
(simp (pf "1*(1#2)=(1#2)"))
(assert "~p*(q*(1#2))+ ~p*(1#2)= ~p*(1#2)+ ~p*(q*(1#2))")
(use "RatPlusComm")
(assume "Eq")
(simp "Eq")
(simp "RatPlusAssoc")
(simp "RatPlusComm")
(simp "RatPlusAssoc")
(simp "RatPlusAssoc")
(assert " ~p*(q*(1#2))+q*(p*(1#2))==0")
(assert "q*(p*(1#2))=p*(q*(1#2))")
(simp "RatTimesAssoc")
(simp "RatTimesAssoc")
(simp-with "RatTimesComm" (pt "q") (pt "p"))
(use "Truth")
(assume "Eq1")
(simp "Eq1")
(use "Truth")
(assume "Eq2")
(drop "Eq")
(simprat "Eq2")
(simp "<-" "RatPlusAssoc")
(simprat "<-" "RatTimesPlusDistrLeft")
(simp (pf "0+RatPlus q~p*(1#2)=RatPlus q~p*(1#2)"))
(use "RatLeZeroTimes")
(use "RatUMinusLeToZeroLePlus")
(ng #t)
(use "p<=q")
(use "Truth")
(use "Truth")
(use "Truth")
(use "Truth")
(use "Truth")
(use "Truth")
(use "Truth")
;; 4
(assume "n" "IH")
(simp "PosRtRDefSucc")
(defnc "a" "PosRtR p(Succ n)")
(simp "<-" "aDef")
(simp "PosRtRDefSucc")
(defnc "b" "PosRtR q(Succ n)")
(simp "<-" "bDef")
(simprat "RatTimesPlusDistrLeft")
(simprat "RatTimesPlusDistrLeft")
(simprat "RatTimesPlusDistr")
(simprat "RatTimesPlusDistr")
(simprat (pf "q*(a*(1#2))+q*(p*RatUDiv a*(1#2))+
     (~p*(b*(1#2))+ ~p*(q*RatUDiv b*(1#2)))==
      q*(a*(1#2))+ ~p*(b*(1#2))
      +(q*(p*RatUDiv a*(1#2))+ ~p*(q*RatUDiv b*(1#2)))"))
(simprat (pf "q*(a*(1#2))+ ~p*(b*(1#2))==(q*a+ ~p*b)*(1#2)"))
(simp (pf "0=RatPlus 0 0"))
(use "RatLeMonPlus")
(use "RatLeZeroTimes")
(simp "aDef")
(simp "bDef")
(use "IH")
(use "Truth")
;; ?^81:0<=q*(p*RatUDiv a*(1#2))+ ~p*(q*RatUDiv b*(1#2))
(simp "RatTimesAssoc")
(simp "RatTimesAssoc")
(simp "RatTimesAssoc")
(simp "RatTimesAssoc")
(simprat "<-" "RatTimesPlusDistrLeft")
(use "RatLeZeroTimes")
;; ?^91:0<=RatTimes q p*RatUDiv a+RatTimes~p q*RatUDiv b
(ng #t)
(simprat (pf "~(p*q*RatUDiv b)==q*p* ~(RatUDiv b)"))
(simprat "<-" "RatTimesPlusDistr")
(use "RatLeZeroTimes")
(use "Truth")
(use "RatLeToZeroLeUMinus")
(use "RatLeUDivUDiv")
(simp "aDef")
(use "RatLtZeroPosRtR")
(simp "aDef")
(simp "bDef")
(use "PosRtRIncrMon")
(use "p<=q")
(ng #t)
(simp-with "RatTimesComm" (pt "p") (pt "q"))
(use "Truth")
(use "Truth")
(use "Truth")
(simprat "RatTimesPlusDistrLeft")
(ng #t)
(use "Truth")
(simp "RatPlusAssoc")
(simp "RatPlusAssoc")
(use "RatPlusCompat")
(simp "<-" "RatPlusAssoc")
(simp "<-" "RatPlusAssoc")
(use "RatPlusCompat")
(use "Truth")
(simp "RatPlusComm")
(use "Truth")
(use "Truth")
;; Proof finished.
;; (cp)
(save "PosRtLIncrMonAux")

;; PosRtLIncrMon
(set-goal "all p,q(p<=q -> all n PosRtL p n<=PosRtL q n)")
(assume "p" "q" "p<=q" )
(ind)
;; 3,4
(ng #t)
(simp "PosTimesComm")
(use "Truth")
;; 4
(assume "n" "IH")
(simp "PosRtL0CompRule")
(simp "PosRtL0CompRule")
(defnc "a" "PosRtR p(Succ n)")
(simp "<-" "aDef")
(defnc "a1" "PosRtR q(Succ n)")
(simp "<-" "a1Def")
(simprat "<-" "RatUMinusUMinus")
(use "RatZeroLePlusToUMinusLe")

(assert "q*RatUDiv a1+ ~(p*RatUDiv a)==(q*a+ ~p*a1)*RatUDiv(a1*a)")
(simprat (pf "q*RatUDiv a1==q*a*RatUDiv a1*RatUDiv a"))
(simprat (pf "~p*RatUDiv a== ~p*a1*RatUDiv a1*RatUDiv a"))
(simp "<-" "RatTimesAssoc")
(simp "<-" "RatTimesAssoc")
(simp "<-" "RatTimesAssoc")
(simprat "<-" "RatUDivTimes")
(ng #t)
(simp "<-" "RatTimesUMinusId")
(simprat "<-" "RatTimesPlusDistrLeft")
(use "Truth")
(use "RatTimesCompat")
(simp "<-" "RatTimesAssoc")
(simprat "RatTimesUDivR")
(use "Truth")

(assert "0<a1")
(simp "a1Def")
(use "RatLtZeroPosRtR")

(assume "0<a1")
(simp "RatAbsId")
(use "0<a1")
(use "RatLtToLe")
(use "0<a1")
(use "Truth")
(simp "<-" "RatTimesAssoc")
(simp "<-" "RatTimesAssoc")
(use "RatTimesCompat")
(use "Truth")
(ng #t)
(simp-with "RatTimesComm" (pt "a") (pt "RatUDiv a1"))
(simp "<-" "RatTimesAssoc")
(simprat "RatTimesUDivR")
(use "Truth")

(assert "0<a")
(simp "aDef")
(use "RatLtZeroPosRtR")

(assume "0<a")
(simp "RatAbsId")
(use "0<a")
(use "RatLtToLe")
(use "0<a")
;; 28
(assume "Eq")
(simprat "Eq")
(use "RatLeZeroTimes")
(simp "aDef")
(simp "a1Def")
(use "PosRtLIncrMonAux")
(use "p<=q")
(use "RatLtToLe")
(use "RatLtZeroUDiv")
(use "RatLtZeroTimes")
(simp "a1Def")
(use "RatLtZeroPosRtR")
(simp "aDef")
(use "RatLtZeroPosRtR")
;; Proof finished.
;; (cp)
(save "PosRtLIncrMon")

;; PosRtRUMinusDiff
(set-goal "all p,q(p<q -> all n (1#2**(Succ n))<=PosRtR q n+ ~(PosRtR p n))")
(assume "p" "q" "p<q")
(ind)
;; 3,4
(simp "PosRtR0CompRule")
(simp "PosRtR0CompRule")
(simp "RatPlusComm")
(use "RatLePlusLInv")
(ng #t)
(use "p<q")
;; 4
(assume "n" "IH")
(ng #t)
(defnc "a1" "PosRtR q n")
(defnc "a" "PosRtR p n")
(simp "<-" "a1Def")
(simp "<-" "aDef")
(simp "<-" "RatTimesUMinusId")
(simprat "<-" "RatTimesPlusDistrLeft")

(assert "a1+q*RatUDiv a1+ ~(a+p*RatUDiv a)=a1+ ~a+q*RatUDiv a1+ ~p*RatUDiv a")
(ng #t)
(simp-with "<-" "RatPlusAssoc" (pt "a1") (pt "q*RatUDiv a1") (pt "~a"))
(simp-with "RatPlusComm" (pt "q*RatUDiv a1") (pt "~a"))
(use "Truth")
(assume "Eq")

(simp "Eq")
(simp "<-" "RatPlusAssoc")
(simprat "RatTimesPlusDistrLeft")
(simp (pf "SZero(2**n)=2**(Succ n)"))
(defnc "m" "Succ n")
(simp "<-" "mDef")
(simp "SZeroPosTimes")
(simp (pf "(1#2*2**m)=RatPlus (1#2*2**m) 0"))
(use "RatLeMonPlus")
(use "RatLeTimesCancelR" (pt "2"))
(use "Truth")
(simp "<-" "RatTimesAssoc")
(ng #t)

(assert "(2#SZero(2**m))==(1#2**m)")
(ng #t)
(use "Truth")
(assume "Eq1")

(drop "Eq")
(simprat "Eq1")
(simp "a1Def")
(simp "aDef")
(simp "mDef")
(use "IH")
;; 53
(simp "a1Def")
(simp "<-" "PosRtL0CompRule")
(simp "aDef")
(simp (pf "~p*RatUDiv(PosRtR p n)= ~(p*RatUDiv(PosRtR p n))"))
(simp "<-" "PosRtL0CompRule")
(simp "RatLeZeroTimes")
(use "Truth")
(use "Truth")
(use "RatLeToZeroLeUMinus")
(use "PosRtLIncrMon")
(use "PosLtToLe")
(use "p<q")
(use "Truth")
(use "Truth")
(use "Truth")
;; Proof finished.
;; (cp)
(save "PosRtRUMinusDiff")

;; PosRtRUMinusDiffCor
(set-goal "all p,q (p<q -> all n PosRtR p n+(1#2**(Succ n))<=PosRtR q n)")
(assume "p" "q" "p<q" "n")
(use "RatLePlusL")
(simp "RatPlusComm")
(use "PosRtRUMinusDiff")
(use "p<q")
;; Proof finished
;; (cp)
(save "PosRtRUMinusDiffCor")

;; Next, we want to show that a_n is a Cauchy sequence with modulus
;;
;;     M(q) := PosLog(p+1)+1+q
;;
;; Therefore, we first show an auxiliary lemma:

;; PosRtRModul
(set-goal "all n,m,p,q(
     n<=m -> 
     Succ(PosLog(PosS p))+q<=n -> PosRtR p n+ ~(PosRtR p m)<=(1#2**q))")
(assume "n" "m" "p" "q" "n<=m" "Mq<=n")
(use "RatLeTrans" (pt "(PosS p#2**n)"))
(use "RatLeTrans" (pt "PosRtR p n+ ~(PosRtL p n)"))
(ng #t)
(simp "<-" "PosRtL0CompRule")
(use "PosRtLeLRCor")
(use "PosRtRLDiff")
;; ?^4:(PosS p#2**n)<=(1#2**q)

(assert "(PosS p#2**n)<=(PosS p#2**(Succ(PosLog(PosS p))+q))")
(ng #t)
(simp "SZeroPosTimes")
(simp (pf "2*(PosS p*2**(PosLog(PosS p)+q))=
           PosS p*2**(Succ(PosLog(PosS p))+q)"))
(use "PosLeMonTimes")
(use "Truth")
(simp "TwoExpPosLe")
(use "PosLeMonPosExp")
(use "Mq<=n")
(use "Truth")
(assume "Hyp")
(use "RatLeTrans" (pt "(PosS p#2**(Succ(PosLog(PosS p))+q))"))
(use "Hyp")
;; ?^20:(PosS p#2**(Succ(PosLog(PosS p))+q))<=(1#2**q)
(ng #t)
(simp (pf "SZero(2**(PosLog(PosS p)+q))=2**(Succ(PosLog(PosS p))+q)"))
(simp "<-" "PosExpTwoNatPlus")
(use "PosLeMonTimes")
(use "PosLtToLe")
(use "PosLtExpTwoSuccLog")
(use "Truth")
(use "Truth")
;; Proof finished.
;; (cp)
(save "PosRtRModul")

;; Let us also define the modulus M as a program constant:

(add-program-constant "PosRtM" (py "pos=>pos=>nat"))
(add-computation-rules
 "PosRtM p q" "Succ(PosLog(PosS p))+q")

;; PosRtMTotal
(set-totality-goal "PosRtM")
(fold-alltotal)
(assume "p")
(fold-alltotal)
(assume "q")
(ng #t)
(use "TotalVar")
;; Proof finished.
;; (cp)
(save-totality)

;; We also show that this really fulfills the monotonicity property:

;; PosRtMMon
(set-goal "all p Mon(PosRtM p)")
(assume "p")
(intro 0)
(assume "q0" "q1" "q0<=q1")
(ng #t)
(simp "PosToNatLe")
(use "q0<=q1")
;; Proof finished
;; (cp)
(save "PosRtMMon")

;; PosRtRCauchy
(set-goal "all p Cauchy(PosRtR p)(PosRtM p)")
(assume "p")
(intro 0)
(assume "q" "n" "m" "Mq<=n" "Mq<=m")
(cases (pt "n<=m"))
;; Case n<=m
(assume "n<=m")
(inst-with-to "PosRtRDecr" (pt "p") (pt "m") (pt "n") "n<=m" "Ineq")
(simp "RatAbsId")
(use "PosRtRModul")
(use "n<=m")
(use "Mq<=n")
(use "RatLeToZeroLeUMinus")
(use "Ineq")
;; Case m<=n
(assume "n!<=m")
(inst-with-to "NatNotLeToLt" (pt "n") (pt "m") "n!<=m" "m<n")
(simp "RatAbsPlusUMinus")
(simp "RatAbsId")
(use "PosRtRModul")
(use "NatLtToLe")
(use "m<n")
(use "Mq<=m")
(use "RatLeToZeroLeUMinus")
(use "PosRtRDecr")
(use "NatLtToLe")
(use "m<n")
;; Proof finished.
;; (cp)
(save "PosRtRCauchy")

;; Next we show that b_n is also a Cauchy sequence with the same modulus:

;; PosRtLModul
(set-goal "all n,m,p,q(
 n<=m -> PosRtM p q<=n -> PosRtL p m+ ~(PosRtL p n)<=(1#2**q))")
(assume "n" "m" "p" "q" "n<=m" "Mq<=n")
;; ?^2:PosRtL p m+ ~(PosRtL p n)<=(1#2**q)
(use "RatLeTrans" (pt "PosRtR p n+ ~(PosRtL p n)"))
(ng #t)
(use "PosRtLeLRCor")
(use "RatLeTrans" (pt "(PosS p#2**n)"))
(use "PosRtRLDiff")
(ng #t)
(use "PosLeTrans" (pt "2**(PosRtM p q)"))
(simp "PosRtM0CompRule")
(simp "<-" "PosExpTwoNatPlus")
(use "PosLeMonTimes")
(use "PosLtToLe")
(use "PosLtExpTwoSuccLog")
(use "Truth")
(use "NatLeMonTwoExp")
(use "Mq<=n")
;; Proof finished.
;; (cp)
(save "PosRtLModul")

;; PosRtLCauchy
(set-goal "all p Cauchy(PosRtL p)(PosRtM p)")
(assume "p")
(intro 0)
(assume "q" "n" "m" "Mq<=n" "Mq<=m")
(cases (pt "n<=m"))
;; Case n<=m
(assume "n<=m")
(simp "RatAbsPlusUMinus")
(simp "RatAbsId")
(use "PosRtLModul")
(use "n<=m")
(use "Mq<=n")
(use "RatLeToZeroLeUMinus")
(use "PosRtLIncr")
(use "n<=m")
;; Case m<=n
(assume "n!<=m")
(inst-with-to "NatNotLeToLt" (pt "n") (pt "m") "n!<=m" "m<n")
(simp "RatAbsId")
(use "PosRtLModul")
(use "NatLtToLe")
(use "m<n")
(use "Mq<=m")
(use "RatLeToZeroLeUMinus")
(use "PosRtLIncr")
(use "NatLtToLe")
(use "m<n")
;; Proof finished.
;; (cp)
(save "PosRtLCauchy")

;; Now, we can finally define the square root of a positive number:

(add-program-constant "PosRt" (py "pos=>rea"))
(add-computation-rules
 "PosRt p" "RealConstr(PosRtR p)(PosRtM p)")

;; PosRtTotal
(set-totality-goal "PosRt")
(fold-alltotal)
(assume "p")
(ng #t)
(use "TotalVar")
;; Proof finished.
;; (cp)
(save "PosRtTotal")

;; PosRtReal
(set-goal "all p Real(PosRt p)")
(assume "p")
(intro 0)
(ng #t)
(use "PosRtRCauchy")
(ng #t)
(use "PosRtMMon")
;; Proof finished.
;; (cp)
(save "PosRtReal")

;; We also want to define the square root via the sequence b_n and
;; prove that this definition equals that of PosRt with a_n.

(add-program-constant "PosRtLLim" (py "pos=>rea"))
(add-computation-rules
 "PosRtLLim p" "RealConstr(PosRtL p)(PosRtM p)")

;; PosRtLLimTotal
(set-totality-goal "PosRtLLim")
(fold-alltotal)
(assume "p")
(ng #t)
(use "TotalVar")
;; Proof finished.
;; (cp)
(save-totality)

;; PosRtLLimReal
(set-goal "all p Real(PosRtLLim p)")
(assume "p")
(intro 0)
(ng #t)
(use "PosRtLCauchy")
(use "PosRtMMon")
;; Proof finished.
;; (cp)
(save "PosRtLLimReal")

;; PosRtLimEq
(set-goal "all p PosRt p===PosRtLLim p")
(assume "p")
(use "RealEqChar2")
(use "PosRtReal")
(use "PosRtLLimReal")
(assume "q")
(defnc "m" "PosRtM p q")
(intro 0 (pt "m"))
(assume "n" "m<=n" )
(simp "RatAbsId")
(use "RatLeTrans" (pt "(PosS p#2**n)"))
(use "PosRtRLDiff")
(ng #t)
(use "PosLeTrans" (pt "2**m"))
(simp "mDef")
(simp "PosRtM0CompRule")
(simp "<-" "PosExpTwoNatPlus")
(use "PosLeMonTimes")
(use "PosLtToLe")
(use "PosLtExpTwoSuccLog")
(use "Truth")
(use "NatLeMonTwoExp")
(use "m<=n")
(use "RatLeToZeroLeUMinus")
(use "PosRtLeLR")
;; Proof finished.
;; (cp)
(save "PosRtLimEq")

;; We also want to prove some basic rewrite rules for the square root:

;;    RealLt 0 Sqrt p 1                    PosRtZeroLt
;;    0<+=Sqrt p                           PosRtZeroLeS
;;    1<+=Sqrt p                           PosRtOneLeS
;;    Sqrt p*Sqrt p=p                      PosRtSquaredId
;;    Sqrt p*Sqrt q=Sqrt(p*q)              PosRtTimes
;;    Sqrt(p*p)=p                          PosRtIdSquared
;;    abs(Sqrt p)=Sqrt p                   PosRtAbsId
;;    p<=q -> Sqrt p<+=Sqrt q              PosRtLeS
;;    p<=q -> Sqrt p<=Sqrt q               PosRtLe

;;    Sqrt p<=p (TODO)
;;    Sqrt p<+=Sqrt q -> p<=q                  PosRtLeSInv
;;    Ex n Sqrt p seq n<=Sqrt q seq n -> p<=q  PosRtExLeToLeInv
;;    Sqrt 1=1                                 PosRtOneEqOne

;; PosRtZeroLt
(set-goal "all p RealLt 0(PosRt p) 1")
(assume "p")
(use "RealLtIntro")
(use "RealPosIntro")
(simp "PosRt0CompRule")
(defnc "as" "PosRtR p")
(simp "<-" "asDef")
(ng #t)
(defnc "n" "Succ(Succ(Succ(Succ(PosLog(PosS p)))))")
(simp "<-" "nDef")
(simp "asDef")
(use "RatLeTrans" (pt "1"))
(use "Truth")
(use "RatLeOnePosRtR")
;; Proof finished.
;; (cp)
(save "PosRtZeroLt")

;; PosRtZeroLeS
(set-goal "all p 0<+=PosRt p")
(assume "p")
(intro 0)
(assume "n")
(ng #t)
(use "RatLtToLe")
(use "RatLtZeroPosRtR")
;; Proof finished.
;; (cp)
(save "PosRtZeroLeS")

;; PosRtOneLeS
(set-goal "all p 1<+=PosRt p")
(assume "p")
(intro 0)
(assume "n")
(ng #t)
(use "RatLeOnePosRtR")
;; Proof finished.
;; (cp)
(save "PosRtOneLeS")

;; PosRtSquaredId
(set-goal "all p PosRt p*PosRt p===p")
(assume "p")
(intro 0)
;; ?^3:PosRt p*PosRt p<<=p
(simpreal "PosRtLimEq")
(use "RealLeSToLe")
(use "RealTimesReal")
(use "PosRtLLimReal")
(use "PosRtLLimReal")
(realproof)
(intro 0)
(assume "n")
(ng #t)
(use "PosRtLApproxUbCor")
;; ?^4:p<<=PosRt p*PosRt p
(use "RealLeSToLe")
(realproof)
(use "RealTimesReal")
(use "PosRtReal")
(use "PosRtReal") 
(intro 0)
(assume "n")
(ng #t)
(use "PosRtRApproxLbCor")
;; Proof finished.
;; (cp)
(save "PosRtSquaredId")

;; PosRtTimes
(set-goal "all p,q PosRt p*PosRt q===PosRt(p*q)")
(assume "p" "q")

(assert "Real(PosRt p)")
(use "PosRtReal")
(assume "RRtp")
(assert "Real(PosRt q)")
(use "PosRtReal")
(assume "RRtq")

(assert "Real(PosRt(p*q))")
(use "PosRtReal")
(assume "RRtpq")

(use "RealEqSquareCancel")
(autoreal)
(intro 0)
(assume "n")
(ng #t)
(use "RatLeZeroTimes")
(use "RatLtToLe")
(use "RatLtZeroPosRtR")
(use "RatLtToLe")
(use "RatLtZeroPosRtR")
(intro 0)
(assume "n")
(ng #t)
(use "RatLtToLe")
(use "RatLtZeroPosRtR")
;; ?^16:PosRt p*PosRt q*(PosRt p*PosRt q)===PosRt(p*q)*PosRt(p*q)
(simpreal "PosRtSquaredId")

(assert "PosRt p*PosRt q*(PosRt p*PosRt q)===PosRt p*PosRt p*(PosRt q*PosRt q)")
(simpreal "<-" "RealTimesAssoc")
(simpreal "<-" "RealTimesAssoc")
(use "RealTimesCompat")
(use "RealEqRefl")
(realproof)
(simpreal "RealTimesComm")
(simpreal "<-" "RealTimesAssoc")
(use "RealTimesCompat")
(use "RealEqRefl")
(realproof)
(use "RealTimesComm")
(autoreal)
(assume "Eq")
(simpreal "Eq")
(simpreal "PosRtSquaredId")
(simpreal "PosRtSquaredId")
(use "RealEqRefl")
(autoreal)
;; Proof finished.
;; (cp)
(save "PosRtTimes")

;; PosRtIdSquared
(set-goal "all p PosRt(p*p)===p")
(assume "p")
(simpreal "<-" "PosRtTimes")
(use "PosRtSquaredId")
;; Proof finished.
;; (cp)
(save "PosRtIdSquared")

;; PosRtAbsId
(set-goal "all p abs(PosRt p)===PosRt p")
(assume "p")
(use "RealEqAbsId")
(use "RealLeSToLe")
(realproof)
(use "PosRtReal")
(use "PosRtZeroLeS")
;; Proof finished.
;; (cp)
(save "PosRtAbsId")

;; PosRtLeS
(set-goal "all p,q(p<=q -> PosRt p<+=PosRt q)")
(assume "p" "q" "p<=q")
(intro 0)
(assume "n")
(ng #t)
(use "PosRtRIncrMon")
(use "p<=q")
;; Proof finished.
;; (cp)
(save "PosRtLeS")

;; PosRtLe
(set-goal "all p,q(p<=q -> PosRt p<<=PosRt q)")
(assume "p" "q" "p<=q")
(use "RealLeSToLe")
(use "PosRtReal")
(use "PosRtReal")
(use "PosRtLeS")
(use "p<=q")
;; Proof finished.
;; (cp)
(save "PosRtLe")

;; PosRtLeSInv
(set-goal "all p,q( PosRt p<+=PosRt q -> p<=q)")
(assume "p" "q" "RtLeS")
(inst-with-to "RealLeSElim" (pt "PosRt p") (pt "PosRt q") "RtLeS" "Hyp")
(inst-with-to "Hyp" (pt "Zero") "nHyp")
(ng "nHyp")
(use "nHyp")
;; Proof finished.
;; (cp)
(save "PosRtLeSInv")

;; PosRtExLeToLeInv
(set-goal "all p,q(ex n (PosRt p)seq n<=(PosRt q)seq n -> p<=q)")
(assume "p" "q" "ExH")
(by-assume "ExH" "n" "LeSeqn")
(use "PosRtRLeToLeId" (pt "n"))
(use "LeSeqn")
;; Proof finished.
;; (cp)
(save "PosRtExLeToLeInv")

;; ;; maybe for later: 
;; ;; PosRtLeInv
;; (set-goal "all p,q( PosRt p<<=PosRt q -> p<=q)")

;; PosRtOneEqOne
(set-goal "PosRt 1===1")
(use "RealEqSToEq")
(use "PosRtReal")
(realproof)
(intro 0)
(ind)
;; 6,7
(ng #t)
(use "Truth")
;; 7
(assume "n" "IH")
(ng)
(simprat "IH")
(ng #t)
(use "Truth")
;; Proof finished.
;; (cp)
(save "PosRtOneEqOne")

;; In preparation of the square root of rational numbers we show that
;; RealUDiv(PosRt p) is well defined:

;; PosRtRealPosOne
(set-goal "all p RealPos(PosRt p)1")
(assume "p")
(use "RealPosIntro")
(simp "PosRt0CompRule")
(simp "RealSeq0CompRule")
(simp "RealMod0CompRule")
(use "RatLeTrans" (pt "1"))
(use "Truth")
(use "RatLeOnePosRtR")
;; Proof finished.
;; (cp)
(save "PosRtRealPosOne")

;; PosRtRealPosAbsOne
(set-goal "all p RealPos abs(PosRt p)1")
(assume "p")
(use "RealPosToPosAbs")
(use "PosRtRealPosOne")
;; Proof finished.
;; (cp)
(save "PosRtRealPosAbsOne")

;; PosRtRealPos
(set-goal "all p,p1 RealPos(PosRt p)p1")
(assume "p" "p1")
(use "RealPosIntro")
(simp "PosRt0CompRule")
(simp "RealSeq0CompRule")
(simp "RealMod0CompRule")
(use "RatLeTrans" (pt "1"))
(use "Truth")
(use "RatLeOnePosRtR")
;; Proof finished.
;; (cp)
(save "PosRtRealPos")

#|
;; Test
(pp (nt (pt "PosRt 2")))
;; RealConstr(PosRtR 2)([p0]Succ(Succ(PosToNat p0)))

(pp (nt (pt "PosRtR 2(PosToNat 2)")))
;; 17#12
(/ 17.0 12)
;; 1.4166666666666667

(pp (nt (pt "PosRtL 2(PosToNat 2)")))
;; 24#17
(/ 24.0 17)
;; 1.411764705882353
|#


