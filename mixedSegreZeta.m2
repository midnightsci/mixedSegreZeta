normalizeGenDegs = (I, N) -> (
    if (not instance(I, Ideal)) or (not isHomogeneous(I)) then (
        error("First input is not a homogeneous ideal.");
    );
    
    -- Make sure N >= n when working with ideals from P^n
    if (N < dim(ring I) - 1) then (
        error("Second input must be integer greater than (projective) dimension of ring for given ideal.");
    );

    R := ring I;
    RN := coefficientRing(R)[gens(R), {x_(length(gens R))..x_(N)}]; -- extended ring R^N;
    D := (max degrees I)#0;

    -- Create new ideal defining same subscheme as I^N with all generators of degree D
    J := ideal(apply(flatten entries gens(sub(I, RN)), i -> 
        if (D - (degree(i))#0) == 0 then (
            i
        ) else (
            i * ideal(apply(gens(RN), j -> j^(D - (degree(i))#0)))
        ))
    );

    return J;
)

multiProjDegrees = (IdealList, tuple) -> (
    if length(IdealList) != length(tuple) then (
        error("Number of elements in input for IdealList does not match number of inputs in input for tuple.");
    );

    for I in IdealList do (
        if (not instance(I, Ideal)) or (not isHomogeneous(I)) then (
            error("Element of first input is not a homogeneous ideal.");
        );
    );

    -- Ensure ideals in IdealList are all equigenerated
    IdealList = apply(IdealList, I -> 
        if (length(unique(flatten degrees(I))) != 1) then (
            I = normalizeGenDegs(I, dim(ring I) - 1)
        ) else (
            I
        )
    );

    for i in tuple do (
        if i < 0 then (
            error("Value in tuple is less than zero.")
        );
    );

    R := ring IdealList#0;
    kk := coefficientRing R;
    n := dim(R) - 1;
    c := n - sum(tuple);
    r := length(tuple);
    S := R[T_1..T_r];

    -- By definition, projective degrees d_(i_1, ..., i_r) = 0 when intersecting with more general
    -- hyperplanes than there are dimensions; bypassing computation.
    if (sum(tuple) > n) or 
        member(true, apply(length(tuple) - 1, i -> tuple#i > numgens(IdealList#i))) then (
            return 0;
    );

    -- General hyperplanes in P^n
    H := sum(c, j -> 
        sub(ideal(sum(n + 1, i -> 
            (-1)^(random(0,1))*random(kk, Height => 10) * (gens(R))#i)), S));

    -- General hyperplanes in P^m1 x ... x P^mr
    K := sum(r, j -> 
        sum(tuple#j, h -> 
            sub(ideal(sum(flatten entries gens(IdealList#j), i -> 
                (-1)^(random(0,1))*random(kk, Height => 10) * i)), S)));

    -- Dehomogenize P^n
    L := sub(ideal(1 - sum(n + 1, i -> (-1)^(random(0,1))*random(kk, Height => 10) * (gens(R))#i)), S);

    -- Dehomogenize P^m1 x ... x P^mr
    P := sum(r, j -> 
        ideal(1 - sum(flatten entries gens(T_(j+1) * sub(ideal(sum(flatten entries gens(IdealList#j), i -> 
            (-1)^(random(0,1))*random(kk, Height => 10) * i)), S)))));

    dimZero := groebnerBasis(H + K + L + P, Strategy => "F4");
    multiProjDegs := numColumns basis(cokernel leadTerm dimZero);

    return multiProjDegs;
)

mixedSegreClass = {Method => MixedSegre, Expansion => Binom} >> opts -> (IdealList) -> (
    if (opts.Method != MixedSegre) and (opts.Method != Tilde) then (
        error("Invalid option for Method given.");
    );

    if (opts.Expansion != MultiSum) and (opts.Expansion != Binom) then (
        error("Invalid option for Expansion given.");
    );

    for I in IdealList do (
        if (not instance(I, Ideal)) or (not isHomogeneous(I)) then (
            error("Element in given list is not a homogeneous ideal.");
        );
    );

    -- Ensure ideals in IdealList are all equigenerated
    IdealList = apply(IdealList, I -> 
        if (length(unique(flatten degrees(I))) != 1) then (
            I = normalizeGenDegs(I, dim(ring I) - 1)
        ) else (
            I
        )
    );

    n := dim(ring((IdealList)#0)) - 1;
    r := length(IdealList);
    idealGenDegs := apply(IdealList, I -> (flatten(degrees I))#0); -- degree of generators for each ideal

    A := ZZ(monoid[H,t_1..t_r]);
    A = A / ideal((A_0)^(n+1));
    aVars := drop(gens A, 1); -- create list of the t_i variables

    G := null;
    allProjDegs := generateDegrees(length(IdealList), n);

    if (opts.Method == MixedSegre) then (
        if (opts.Expansion == Binom) then (
            D := apply(IdealList, I -> (max degrees I)#0);
            allMultiProjDegs := hashTable(apply(allProjDegs, i -> {i, multiProjDegrees(IdealList, i)}));

            binomSumTerms := apply(allProjDegs, i -> {i, generateDegrees(i, n)});
            allSK := apply(binomSumTerms, b -> (-1) * sum(apply(b#1, i -> 
                product(apply(r, j -> binomial((b#0)#j, i#j) * (-D#j)^((b#0)#j - i#j))) * allMultiProjDegs#i)) 
                    * A_0^(sum(b#0)) * product(numgens A - 1, k -> A_(k+1)^((b#0)#(k)))
            );

            G = (-1) * sum(allSK);
        ) else (
            G = sum(apply(allProjDegs, i -> 
                (multiProjDegrees(IdealList, i) * A_0^(sum(i)) * product(apply(aVars, i, (a,y) -> a^y)))
                    // (product(apply(r, j -> (1 + idealGenDegs#j * A_0 * aVars#j)^(i#j + 1))))
                )
            );
        )
    ) else ( -- Implementation for tildeMixedSegre
        D := apply(IdealList, I -> (max degrees I)#0);
        allMultiProjDegs := hashTable(apply(allProjDegs, i -> {i, multiProjDegrees(IdealList, i)}));

        binomSumTerms := apply(allProjDegs, i -> {i, generateDegrees(i, n)});
        allSK := apply(binomSumTerms, b -> (-1) * sum(apply(b#1, i -> 
            product(apply(r, j -> binomial((b#0)#j, i#j) * (-D#j)^((b#0)#j - i#j))) * allMultiProjDegs#i)) 
                * A_0^(sum(b#0)) * product(numgens A - 1, k -> A_(k+1)^((b#0)#(k))) * ( ((sum(b#0))!) / (product(apply(b#0, k -> k!))) ) 
        );

        G = (-1) * sum(allSK);
    );

    return 1 - G;
)

rationalMixedSegreZeta = {Method => MixedSegre, Terms => 0} >> opts -> (IdealList) -> (
    if (opts.Method != MixedSegre) and (opts.Method != Tilde) then (
        error("Invalid option for Method given.");
    );

    if (opts.Terms < 0) or (not instance(opts.Terms, ZZ)) then (
        error("Invalid value for number of terms of mixed Segre class provided.")
    );

    for I in IdealList do (
        if (not instance(I, Ideal)) or (not isHomogeneous(I)) then
            error("Element in given list is not a homogeneous ideal.");
    );

    R := ring((IdealList)#0);
    n := dim R - 1;
    r := length(IdealList);

    -- Create list of number of generators of each ideal in IdealList
    m := for I in IdealList list (
        numgens(I)
    );

    N := null;
    RN := null;

    -- Set up the "large enough" ring R^N required by the numerator of the (mixed) Segre zeta function
    if opts.Method == Tilde then (
        -- Required value for N must not truncate/eliminate variables in generators of I
        idealVars := unique(flatten(apply(IdealList, I -> support I)));
        N = max(product(m), length(idealVars) - 1);

        if N > (length(idealVars) - 1) then (
            remainingRingVars := rsort(toList(set(gens R) - set(idealVars)));
            
            if N >= (length(remainingRingVars) + length(idealVars) - 1) then (
                RN = coefficientRing(R)[x_0..x_N];
            ) else (
                additionalVars = take(N - (length(idealVars) - 1), remainingRingVars);
                idealVars = rsort(join(idealVars, additionalVars));
                RN = coefficientRing(R)[idealVars];
            );
        ) else (
            RN = coefficientRing(R)[idealVars];
        );
    ) else if (r + sum(m) - 1 >= n) then (
        N = r + sum(m) - 1;
        RN = coefficientRing(R)[x_0..x_N];
    ) else (
        N = r + sum(m) - 1;
        idealVars := rsort(unique(flatten(apply(IdealList, I -> support I))));
        varsNeeded = N - length(idealVars) + 1;

        if (varsNeeded <= 0) then (
            RN = coefficientRing(R)[idealVars];
            N = length(idealVars) - 1;
        ) else (
            additionalVars = take(rsort(toList(set(gens R) - set(idealVars))), varsNeeded + 1);
            idealVars = rsort(join(idealVars, additionalVars));
            RN = coefficientRing(R)[idealVars];
        );
    );
    
    -- Move ideals to extended ring R^N
    IdealList = apply(IdealList, I ->
        I = sub(I, RN)
    );

    -- Create Chow ring
    A := ZZ(monoid[H,t_1..t_r]);
    A = A / ideal(A_0^(N + 1));

    zetaFunction := null;

    if opts.Method == MixedSegre then (
        -- Compute denominator of mixed Segre zeta function that is also used when computing numerator
        genDegrees := apply(IdealList, I -> flatten(degrees(I)) );
        P := product( length genDegrees, i -> product(length(genDegrees#i), j -> (1 + genDegrees#i#j * A_0 * A_(i + 1))) );

        zetaNumerator := sub(mixedSegreClass(IdealList, Expansion => Binom), A) * P;

        zetaFunction = expression(zetaNumerator(1)) / expression(factor(P(1)));
    ) else (
        -- Compute denominator of mixed Segre zeta function that is also used when computing numerator
        genDegrees := flatten(degrees(product(IdealList)));
        P := product(length(genDegrees), j -> (1 + genDegrees#j * A_0 * A_1));

        -- Create new Chow ring where variables t_i are evaluated at t
        B := ZZ(monoid[H, t]);
        B = B / ideal(B_0^(N + 1));

        zetaNumerator := sub(mixedSegreClass(IdealList, Method => Tilde), A);

        -- Create mapping to move from Chow ring A to Chow ring B
        subsList := apply(length(gens A), i -> 
            if (i == 0) then (
                A_i => B_i
            ) else (
                A_i => B_1
            )
        );

        zetaNumerator = sub(zetaNumerator, subsList) * sub(P, subsList);
        zetaFunction = expression(zetaNumerator(1)) / expression(factor((sub(P, subsList))(1)));
    );

    if opts.Terms == 0 then (
        return zetaFunction;
    ) else (
        return seriesExpansion(zetaFunction, opts.Terms);
    );

    -- Return error if we didn't return either the mixed Segre zeta function or an expansion
    return error("Error in computation.");
)

seriesExpansion = (genFunc, int) -> (
    if (not instance(genFunc, Divide)) and ((not instance(genFunc, List)) or (length(genFunc) != 2)) then (
        error("Invalid first input given. First input must be of class Divide or a list of two polynomials.");
    );

    if (int < 0) or (not instance(int, ZZ)) then (
        error("Invalid value for desired maximum term degree.");
    );

    numer := null;
    denom := null;
    R := null;

    if instance(genFunc, List) then (
        numer = genFunc#0;
        denom = factor(genFunc#1);
        R = ring(numer);
    ) else (
        numer = numerator(genFunc);
        denom = denominator(genFunc);
        R = ring(denom#0#0);
        use R;

        -- Convert numer and denom to strings then take value of them
        -- so they are polynomials in R and no longer have type Expression
        numer = value(toString(numer));
        denom = factor(value(toString(denom)));
    );

    -- Product of first n terms of each generating function
    expandedProduct := product(
        for p in denom list ( 
            sum(int+1, k -> binomial(p#1 + k - 1, k) * (-(p#0 - 1))^k)
        )
    );

    -- Multiply with numerator and truncate to first n terms
    truncatedTerms := expandedProduct * numer;
    truncatedTerms = sub(truncatedTerms, R / (ideal(gens R))^(int + 1) ); -- Truncate terms with sum of degrees > int
    polyRing := coefficientRing(R)[R_1..R_(numgens R - 1)];
    truncatedTerms = sub(truncatedTerms, polyRing ); -- Move to polynomial ring

    return truncatedTerms;
)

vogelDegree = {Method => ProjectiveDegrees} >> opts -> (Idl, Part) -> (
    if (not instance(Idl, Ideal)) or (not isHomogeneous(Idl)) then (
        error("Element given is not a homogeneous ideal.");
    );

    if (opts.Method != ProjectiveDegrees) and (opts.Method != Satur) then (
        error("Invalid option given for Method.");
    );

    if (not instance(Part, ZZ)) or (Part < 0) then (
        error("Second input is not a nonnegative integer.");
    );

    -- Ensure that Idl is equigenerated
    if (length(unique(flatten degrees(Idl))) != 1) then (
        Idl = normalizeGenDegs(Idl, dim(ring Idl) - 1);
    );

    R = ring Idl;
    n := dim R - 1;
    D := (max degrees Idl)#0;
    J := generalGenerators(Idl, n);

    ithPart := null;

    if (Part == 0) then (
        return 0; -- Degree of the 0th Vogel cycle is 0
    );

    if opts.Method == ProjectiveDegrees then (
        ithPart = sum(Part + 1, j ->
            sum(j + 1, k ->
                binomial(Part - 1, j - 1) * binomial(j, k) * (-1)^(j - k + 1) * D^(Part - k) * multiProjDegrees({Idl}, {k})
            )
        );

        return(ithPart);
    ) else (
        if (Part == 1) then (
            return degree( (saturate(ideal(J#(Part - 1)), Idl)) / (ideal(J#(Part - 1))) );
        ) else (
            return (
                degree( (saturate(((saturate(ideal(take(J, Part - 1)), Idl)) + ideal(J#(Part - 1))), Idl)) 
                        / ((saturate(ideal(take(J, Part - 1)), Idl)) + ideal(J#(Part - 1)))
                )
            );
        );
    );

    -- Return an error if computation did not return Segre class or ith part of Segre class
    return error("Error in computation.");
)

segreViaVogel = {Part => -1} >> opts -> (Idl) -> (
    if (not instance(Idl, Ideal)) or (not isHomogeneous(Idl)) then (
        error("Element given is not a homogeneous ideal.");
    );

    if (opts.Part < -1) or (not instance(opts.Part, ZZ)) then (
        error("Invalid value for number of terms of Segre class provided.");
    );

    -- Ensure that Idl is equigenerated
    if (length(unique(flatten degrees(Idl))) != 1) then (
        Idl = normalizeGenDegs(Idl, dim(ring Idl) - 1);
    );

    R = ring Idl;
    n := dim R - 1;
    D := (max degrees Idl)#0;
    J := generalGenerators(Idl, n);

    -- Make the Chow ring
    H := symbol H;
    A := ZZ(monoid[H]);
    A = A / ideal((A_0)^(n + 1));

    G := null;
    ithPart := null;

    if opts.Part == -1 then (
        G = sum(n + 1, i ->
        if (i == 0) then (
            i
        ) else (
            sum(i + 1, j ->
                if (j == 0) then (
                    j -- 0th Vogel cycle has degree 0
                ) else if (j == 1) then (
                    binomial(i - 1, j - 1) * (-1)^(i - j) * D^(i - j) *
                        vogelDegree(Idl, j, Method => Satur)
                ) else (
                    binomial(i - 1, j - 1) * (-1)^(i - j) * D^(i - j) *
                        vogelDegree(Idl, j, Method => Satur)
                )
            ) 
        ) * (A_0)^i
    );

        return(G);
    ) else (
        ithPart = sum(opts.Part + 1, j ->
            if (j == 0) then (
                j
            ) else if (j == 1) then (
                (-1)^(opts.Part - j) * D^(opts.Part - j) *
                    vogelDegree(Idl, j, Method => Satur)
            ) else (
                binomial(opts.Part - 1, j - 1) * (-1)^(opts.Part - j) * D^(opts.Part - j) *
                    vogelDegree(Idl, j, Method => Satur)
            )
        );

        return(ithPart * (A_0)^(opts.Part));
    );

    -- Return an error if computation did not return Segre class or ith part of Segre class
    return error("Error in computation.");
)

integralOver = (Idl1, Idl2) -> (
    if (not instance(Idl1, Ideal)) or (not isHomogeneous(Idl1)) then (
        error("First input is not a homogeneous ideal.");
    );

    if (not instance(Idl2, Ideal)) or (not isHomogeneous(Idl2)) then (
        error("Second input is not a homogeneous ideal.");
    );

    if (not (isSubset(Idl1, Idl2) or isSubset(Idl2, Idl1))) then (
        error("No containment of ideals for ideals given.");
    );

    zetaI := rationalMixedSegreZeta({Idl1});
    zetaJ := rationalMixedSegreZeta({Idl2});

    -- Get zetaI and zetaJ into the same ring so we can compare them
    zetaI = sub(zetaI, ring zetaJ);

    return zetaI == zetaJ;
)

generalGenerators = (Idl, num) -> (
    if (not ((instance(Idl, Ideal) and isHomogeneous(Idl)) or instance(Idl, Ring))) then (
        error("Element given is not a homogeneous ideal nor a ring.");
    );

    return(apply(num, j -> 
        sum(apply(flatten entries gens Idl, i -> 
            random(QQ, Height => 10) * i )
        ))
    );
)

generateDegrees = method(TypicalValue => List);
generateDegrees(List, ZZ) := (degsTuple, n) -> (
    if (not instance(degsTuple, List)) then (
        error("List not given.");
    );

    for i in degsTuple do (
        if (not instance(i, ZZ)) or (i < 0) then (
            error("Element in list is a negative integer.");
        );
    );

    allDegrees := apply(degsTuple, i -> toList(0..i));

    -- Create a list where each entry is a sequence (a_0, ..., a_r)
    -- where 0 <= a_i <= degsTuple#i and r = length(degsTuple)
    degCombos := fold(allDegrees, (i,j) -> toList((i**j)/splice));

    -- If degCombos is a list of integers, turn into list of single item lists
    if instance(degCombos#0, ZZ) then (
        degCombos = apply(degCombos, i -> {i})
    );

    -- Turn sequences into lists
    if instance(degCombos#0, Sequence) then (
        degCombos = apply(degCombos, i -> toList(i))
    );

    -- Retain combinations with sum <= n
    if instance(degCombos#0, List) then (
        degCombos = select(degCombos, i -> sum(i) <= n)
    );

    return degCombos;
)

generateDegrees(ZZ, ZZ) := (len, n) -> (
    return generateDegrees(toList(len:n), n);
)