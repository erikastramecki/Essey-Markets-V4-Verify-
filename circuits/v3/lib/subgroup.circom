pragma circom 2.1.6;

// Edwards addition, unconstrained. This is only a witness hint.
// Denominator 0 (possible off-curve) is rewritten to 1 so the hint still
// returns a field element; BabyCheck then rejects the point.
function edwardsX(x1, y1, x2, y2) {
    var d = 168696;
    var beta = x1 * y2;
    var gamma = y1 * x2;
    var tau = beta * gamma;
    var den = 1 + d * tau;
    var safe = den + (den == 0);
    return (beta + gamma) / safe;
}

function edwardsY(x1, y1, x2, y2) {
    var a = 168700;
    var d = 168696;
    var beta = x1 * y2;
    var gamma = y1 * x2;
    var delta = (-a * x1 + y1) * (x2 + y2);
    var tau = beta * gamma;
    var den = 1 - d * tau;
    var safe = den + (den == 0);
    return (delta + a * beta - gamma) / safe;
}

// P' = [8^(-1) mod l] P, little-endian bits of the inverse.
// l = 2736030358979909402780800718157159386076813972158567259200215660948447373041
// 8 * inv8 = 1 (mod l). which = 0 returns x, which = 1 returns y, from one
// double-and-add so the two coordinates cannot drift.
// The caller assigns both with <-- and MUST constrain BabyCheck(P') and
// 8*P' === P (three BabyDbl). Without BabyCheck an off-curve P' makes the
// doubles say nothing about the prime-order subgroup.
function mulByInv8Coord(x, y, which) {
    var BIT[251] = [1,1,0,0,1,0,0,0,0,1,0,0,0,0,0,0,1,0,1,1,1,1,1,1,1,0,0,0,1,1,0,1,0,0,0,0,0,1,1,1,0,0,1,0,0,0,1,0,0,0,1,0,0,0,0,1,0,1,0,1,1,0,0,0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,1,1,0,0,1,1,1,1,1,1,1,0,0,0,1,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,1,1,0,1,0,1,1,1,0,1,0,1,1,0,0,0,1,0,1,0,1,0,1,1,0,1,0,0,1,0,0,0,1,0,1,0,1,0,0,0,1,1,0,1,1,1,1,1,1,1,1,1,0,0,1,1,1,1,0,0,0,1,1,0,0,0,1,0,1,0,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0,0,1,1,0,1,1,0,1,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0,1,0,1,0,0,1,0,0,0,1,1,1,1,1,0,1,0,1,0,0,1,0,1,0,1];

    var accX = 0;
    var accY = 1;
    var baseX = x;
    var baseY = y;
    for (var i = 0; i < 251; i++) {
        var sumX = edwardsX(accX, accY, baseX, baseY);
        var sumY = edwardsY(accX, accY, baseX, baseY);
        var bit = BIT[i];
        accX = bit * (sumX - accX) + accX;
        accY = bit * (sumY - accY) + accY;
        if (i < 250) {
            var nextX = edwardsX(baseX, baseY, baseX, baseY);
            var nextY = edwardsY(baseX, baseY, baseX, baseY);
            baseX = nextX;
            baseY = nextY;
        }
    }
    return which == 0 ? accX : accY;
}
